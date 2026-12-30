import Gubby.State
/-!
Rendering (F4): from an expression to LaTeX. An expression that is not built from kinds and symbols has no
rendering, so a block that contains one is rejected.
-/
open Lean Meta

namespace Gubby

/-- A rendered part. `math` says that it is a formula, which prose sets between `$` signs. -/
structure R where
  tex : String
  math : Bool := false
  deriving Inhabited

def R.inText (r : R) : String := if r.math then s!"${r.tex}$" else r.tex
/-- Formulas consist of formulas: a term that is worded cannot be part of one. -/
def R.inMath (r : R) : MetaM String := do
  unless r.math do throwError "'{r.tex}' is in words, and so cannot be part of a formula"
  return r.tex

inductive Num | sg | pl deriving BEq, Inhabited

structure RenderCtx where
  /-- The symbols whose definienda are set in bold. -/
  defining : List Name := []

abbrev RenderM := ReaderT RenderCtx MetaM

/-! ### Text -/

def greek : List (Char × String) :=
  [('α', "\\alpha"), ('β', "\\beta"), ('γ', "\\gamma"), ('δ', "\\delta"), ('ε', "\\varepsilon"), ('ζ', "\\zeta"),
   ('η', "\\eta"), ('ι', "\\iota"), ('κ', "\\kappa"), ('μ', "\\mu"), ('σ', "\\sigma"), ('τ', "\\tau"),
   ('φ', "\\varphi"), ('ω', "\\omega"), ('Γ', "\\Gamma"), ('Δ', "\\Delta"), ('Σ', "\\Sigma")]

def subscripts : List (Char × Char) :=
  [('₀', '0'), ('₁', '1'), ('₂', '2'), ('₃', '3'), ('₄', '4'), ('₅', '5'), ('₆', '6'), ('₇', '7'), ('₈', '8'), ('₉', '9')]

/-- A variable's base and subscript, in LaTeX: `Γ₁` and `Γ_I` give `\Gamma` and `1`, `I`. -/
def varParts (s : String) : String × String := Id.run do
  let mut base := ""
  let mut sub := ""
  let mut inSub := false
  for c in s.toList do
    if let some d := subscripts.lookup c then sub := sub.push d
    else if c == '_' then inSub := true
    else
      let t := match greek.lookup c with | some g => g ++ " " | none => c.toString
      if inSub then sub := sub ++ t else base := base ++ t
  return (base.trimAscii.toString, sub.trimAscii.toString)

def varTeX (s : String) (extra : String := "") : String :=
  let (b, i) := varParts s
  let i := if i.isEmpty then extra else if extra.isEmpty then i else i ++ "," ++ extra
  if i.isEmpty then b else b ++ "_{" ++ i ++ "}"

/-- A family's variable is named `X..k`, where `k` names its length. -/
def familyParts (n : Name) : Option (String × String) :=
  match n.eraseMacroScopes.toString (escape := false) |>.splitOn ".." with
  | [x, k] => some (x, k)
  | _ => none

def familyTeX (x lo hi : String) (sep : String := ", ") : String :=
  varTeX x lo ++ sep ++ "\\dots" ++ sep ++ varTeX x hi

/-- The first letter that is read, for the choice between "a" and "an". -/
partial def firstWord (s : List Char) : String :=
  match s with
  | [] => ""
  | '\\' :: r =>
    let command := String.ofList (r.takeWhile Char.isAlpha)
    let r := r.dropWhile Char.isAlpha
    -- the first argument of a link is not read
    firstWord (if command == "gubbylink" then (r.dropWhile (· != '}')).drop 1 else r)
  | '{' :: r | ' ' :: r | '$' :: r => firstWord r
  | r => String.ofList (r.takeWhile Char.isAlpha)

def article (s : String) : String :=
  let w := (firstWord s.toList).toLower
  let vowel := w.length > 0 && "aeiou".toList.contains (w.toList.head!)
  let an := vowel && !(["uni", "use", "eu", "one"].any (w.startsWith ·)) || ["hour", "honest"].any (w.startsWith ·)
  (if an then "an " else "a ") ++ s

def capitalize (s : String) : String :=
  match s.toList with
  | c :: r => String.ofList (c.toUpper :: r)
  | [] => s

/-- Fills the slots `⟨…⟩` of a phrasing. `slot` gets the slot's text, and whether it is inside a formula. -/
def fill {m : Type → Type} [Monad m] (p : String) (slot : String → Bool → m String) : m String := do
  let mut out := ""
  let mut math := false
  let mut cur : Option String := none
  for c in p.toList do
    match cur with
    | some s => if c == '⟩' then out := out ++ (← slot s math); cur := none else cur := some (s.push c)
    | none =>
      if c == '⟨' then cur := some ""
      else
        if c == '$' then math := !math
        out := out.push c
  return out

def joinAnd (xs : List String) : String :=
  match xs with
  | [] => ""
  | [x] => x
  | [x, y] => s!"{x} and {y}"
  | _ => ", ".intercalate xs.dropLast ++ ", and " ++ xs.getLast!

/-! ### Expressions -/

/-- The phrasing number that the expression names, and the expression. -/
partial def unphrase (e : Expr) (n : Nat := 0) : Nat × Expr :=
  let number (d : MData) : Nat := match d.find `phrasing with | some (.ofNat k) => k | _ => n
  match e with
  | .mdata d b => unphrase b (number d)
  | .app .. =>
    -- `k⟪1⟫ a b` is `(k a b)⟪1⟫`
    match e.getAppFn with
    | .mdata d f => (unphrase (mkAppN f e.getAppArgs) (number d))
    | _ => (n, e)
  | _ => (n, e)

def headSymbol? (f : Expr) : RenderM (Option Symbol) := do
  match f with
  | .const c _ => return symbol? (← getEnv) c
  | _ => return none

def explicitArgs (f : Expr) (args : Array Expr) : MetaM (Array Expr) := do
  let info ← getFunInfoNArgs f args.size
  return (args.zip info.paramInfo).filterMap fun (a, i) => if i.isExplicit then some a else none

/-- The word or words of a definiendum: bold where it is defined, and a link elsewhere. -/
def nameTeX (s : Symbol) (text : String) : RenderM String := do
  if (← read).defining.contains s.decl then return "\\textbf{" ++ text ++ "}"
  return "\\gubbylink{" ++ s.block.toString ++ "}{" ++ text ++ "}"

def notGubby {α : Type} (e : Expr) (what : String) : MetaM α :=
  throwError "this is not a Gubby expression that can be rendered as {what}:{indentExpr e}"

def isList (e : Expr) : MetaM Bool := return (← whnfR (← inferType e)).isAppOf ``List

/-- An argument of a kind: opened, if it binds a variable. -/
structure Arg where
  e : Expr
  var? : Option String := none
  isFamily : Bool := false

mutual

/-- Runs `k` with every explicit argument that is a function opened. A noun that is given a variable from outside
uses it in place of its own. -/
partial def withArgs {α : Type} (args : List Expr) (outer? : Option Name) (k : Array Arg → RenderM α)
    (done : Array Arg := #[]) : RenderM α := do
  match args with
  | [] => k done
  | a :: rest =>
    match (unphrase a).2 with
    | .lam n t b _ =>
      let n := outer?.getD n
      withLocalDeclD n t fun x => do
        withArgs rest outer? k (done.push { e := b.instantiate1 x, var? := some (n.eraseMacroScopes.toString (escape := false)), isFamily := (familyParts n).isSome })
    | _ => withArgs rest outer? k (done.push { e := a })

partial def term (e : Expr) : RenderM R := do
  let (n, e) := unphrase e
  let e ← instantiateMVars e
  match e with
  | .fvar x =>
    let name ← x.getUserName
    match familyParts name with
    | some (b, k) => return { tex := familyTeX b "1" (varTeX k), math := true }
    | none => return { tex := varTeX (name.eraseMacroScopes.toString (escape := false)), math := true }
  | _ =>
  if let some k ← getNatValue? e then return { tex := toString k, math := true }
  match_expr e with
  | List.nil _ => return { tex := emptyFamily, math := true }
  | HAdd.hAdd _ _ _ _ a b => return { tex := s!"{(← (← term a).inMath)} + {(← (← term b).inMath)}", math := true }
  | List.cons _ a l =>
    let a := (← (← term a).inMath)
    if (unphrase l).2.isAppOf ``List.nil then return { tex := a, math := true }
    return { tex := s!"{a}, {(← (← term l).inMath)}", math := true }
  | HAppend.hAppend _ _ _ _ a b => return { tex := s!"{(← (← term a).inMath)}, {(← (← term b).inMath)}", math := true }
  | _ =>
    let f := e.getAppFn
    let args ← explicitArgs f e.getAppArgs
    if let some s ← headSymbol? f then
      if s.cat == .Term || s.cat == .Fo then return ← symbolTerm s n args
    if let .const c _ := f then
      if let some k := kinds.lookup c then
        if k.cat == .Term then return { tex := ← kindTeX c k n args .sg none }
    notGubby e "a term"

/-- An occurrence of a function or a formula. Its default wording is its notation, if it has one, and number 1 is
"the ν w". -/
partial def symbolTerm (s : Symbol) (n : Nat) (args : Array Expr) : RenderM R := do
  let written ← s.notation?.mapM fun p => fill p fun slot _ => do
    -- `⟨x|sep⟩` separates the members of the family `x` with `sep` instead of a comma
    let (slot, sep?) := match slot.splitOn "|" with | [a, b] => (a, some b) | _ => (slot, none)
    let some i := s.args.findIdx? (·.toString == slot) | throwError "the notation of {s.decl} has no argument '{slot}'"
    match sep? with
    | some sep => family args[i]! sep
    | none => return ← (← term args[i]!).inMath
  -- the wordings in order: the notation, the words, and the further wordings
  let words := (s.wording?.toArray ++ s.more).map some
  let wordings := if written.isSome then #[none] ++ words else words
  match wordings[n]? with
  | some none => return { tex := written.get!, math := true }
  | some (some w) => return { tex := ← form s w .sg none args written }
  | none => throwError "{s.decl} has no term wording {n}"

/-- The members of a family, separated by `sep`. -/
partial def family (e : Expr) (sep : String) : RenderM String := do
  let e := (unphrase e).2
  if let .fvar x := e then
    if let some (b, k) := familyParts (← x.getUserName) then return familyTeX b "1" (varTeX k) sep
  match_expr e with
  | List.cons _ a l =>
    if (unphrase l).2.isAppOf ``List.nil then return (← (← term a).inMath)
    return (← (← term a).inMath) ++ sep ++ (← family l sep)
  | HAppend.hAppend _ _ _ _ a b => return (← family a sep) ++ sep ++ (← family b sep)
  | _ => return (← (← term e).inMath)

/-- A term form with its name and arguments. -/
partial def form (s : Symbol) (w : Wording) (num : Num) (var? : Option String) (args : Array Expr)
    (written : Option String := none) : RenderM String := do
  let some f := forms.lookup w.form | throwError "there is no term form '{w.form}'"
  fill (if num == .pl then f.pl else f.sg) fun slot _ => do
    match slot with
    | "n" => nameTeX s (if num == .pl then w.pl else w.sg)
    | "v" => return match var? with | some v => " " ++ v | none => ""
    | "w" => return match written with | some t => s!" ${t}$" | none => ""
    | _ =>
      let some i := slot.toNat? | throwError "invalid slot '{slot}' in the term form '{w.form}'"
      let some a := args[i - 1]? | throwError "{s.decl} is missing an argument of its term form"
      return (← term a).inText

/-- A noun, that is, a predicate that is used as one. `var?` is the variable that it introduces. -/
partial def noun (e : Expr) (num : Num) (var? : Option Name) : RenderM String := do
  let (n, e) := unphrase e
  let f := e.getAppFn
  let args ← explicitArgs f e.getAppArgs
  if let some s ← headSymbol? f then
    if s.cat == .N then
      if let some w := s.wording? then
        return ← form s w num (var?.map varText) args
  if let .const c _ := f then
    if let some k := kinds.lookup c then
      if k.cat == .N then return ← kindTeX c k n args num var?
  notGubby e "a noun"

/-- The variables that a noun introduces, such as "$T$ and $U$", which are given as the name `T&U`. -/
partial def varText (v : Name) : String :=
  let vs := (v.eraseMacroScopes.toString (escape := false)).splitOn "&"
  if vs.length > 1 then joinAnd (vs.map fun x => varText (.mkSimple x)) else
  match familyParts v with
  | some (b, k) => s!"${familyTeX b "1" (varTeX k)}$"
  | none => s!"${varTeX (v.eraseMacroScopes.toString (escape := false))}$"

/-- A verb phrase: a predicate that is said of a subject. -/
partial def verbPhrase (e : Expr) (num : Num) (neg : Bool := false) : RenderM String := do
  let (n, e) := unphrase e
  let be := (if num == .pl then "are" else "is") ++ (if neg then " not" else "")
  let f := e.getAppFn
  let args ← explicitArgs f e.getAppArgs
  if let some s ← headSymbol? f then
    if let some w := s.wording? then
      match s.cat with
      | .N => return s!"{be} {← nounPhrase e num}"
      | .AP => return s!"{be} {← form s w num none args}"
      | .VP =>
        if neg then return (if num == .pl then "do not " else "does not ") ++ (← form s w .pl none args)
        return ← form s w num none args
      | _ => pure ()
  if let .const c _ := f then
    if let some k := kinds.lookup c then
      match k.cat with
      | .VP => if !neg then return ← kindTeX c k n args num none
      | .N => return s!"{be} {← nounPhrase e num}"
      | _ => pure ()
  notGubby e "a verb phrase"

/-- A noun as a complement: with its article in the singular. -/
partial def nounPhrase (e : Expr) (num : Num) : RenderM String := do
  if num == .pl then noun e .pl none else return article (← noun e .sg none)

partial def adjective (e : Expr) : RenderM String := do
  let f := (unphrase e).2.getAppFn
  if let some s ← headSymbol? f then
    if s.cat == .AP then
      if let some w := s.wording? then
        return ← form s w .sg none (← explicitArgs f (unphrase e).2.getAppArgs)
  notGubby e "an adjective"

partial def sentence (e : Expr) : RenderM String := do
  let (n, e) := unphrase (← instantiateMVars e)
  let f := e.getAppFn
  if let some s ← headSymbol? f then
    match s.cat with
    | .Fo | .Term =>
      return (← symbolTerm s n (← explicitArgs f e.getAppArgs)).inText
    | _ =>
      let some x := e.getAppArgs.back? | notGubby e "a sentence"
      return s!"{(← term x).inText} {← verbPhrase e.appFn! (← numberOf x)}"
  if let .const c _ := f then
    if let some k := kinds.lookup c then
      if k.cat == .S || k.cat == .Fo then return ← kindTeX c k n (← explicitArgs f e.getAppArgs) .sg none
  notGubby e "a sentence"

partial def numberOf (x : Expr) : RenderM Num := do
  let x := (unphrase x).2
  return if ← isList x then .pl else .sg

/-- An expression of any category, where its type decides which. -/
partial def any (e : Expr) (num : Num) (var? : Option Name) : RenderM R := do
  if (unphrase e).2.isFVar then return ← term e
  let t ← whnfR (← inferType e)
  if t.isProp then return { tex := ← sentence e }
  if t.isForall then return { tex := ← noun e num var? }
  term e

partial def kindTeX (c : Name) (k : KindInfo) (n : Nat) (args : Array Expr) (num : Num) (outer? : Option Name) : RenderM String := do
  let some p := k.phrasings[n]? | throwError "the kind '{c}' has no phrasing {n}"
  withArgs args.toList outer? fun as => fill p fun slot math => do
    let bad {β : Type} : RenderM β := throwError "invalid slot '{slot}' in a phrasing of '{c}'"
    -- the slot is `i`, `i.x`, `i:mode`, `i@j` or `i:mode@j`
    let (slot', at?) := match slot.splitOn "@" with | [a, b] => (a, b.toNat?) | _ => (slot, none)
    let (idx, mode) := match slot'.splitOn ":" with | [a, m] => (a, m) | _ => (slot', "")
    if let [i, "x"] := idx.splitOn "." then
      let some v := i.toNat?.bind (as[·]?) |>.bind (·.var?) | bad
      return varText (.mkSimple v)
    let some a := idx.toNat?.bind (as[·]?) | bad
    let var? : Option Name ← match at? with
      | some j => match as[j]?.bind (·.var?) with
        | some v => pure (some (.mkSimple v))
        | none => pure outer?
      | none => pure outer?
    match mode with
    | "" =>
      let r ← any a.e num var?
      if math then r.inMath else pure r.inText
    | "a" => return article (← noun a.e .sg var?)
    | "pl" => noun a.e .pl var?
    | "novar" => noun a.e num none
    | "ap" => adjective a.e
    | "vp" => verbPhrase a.e (← subjectNumber as a num)
    | "nvp" => verbPhrase a.e (← subjectNumber as a num) (neg := true)
    | "items" => items a.e
    | _ =>
      let [m, j] := mode.splitOn " " | bad
      let some j := j.toNat?.bind (as[·]?) | bad
      let .fvar x := (unphrase a.e).2 | throwError "only the members of a family can be counted from a place"
      let some (b, hi) := familyParts (← x.getUserName) | throwError "only the members of a family can be counted from a place"
      let j := (← (← term j.e).inMath)
      match m with
      | "from" => return s!"${familyTeX b (j ++ "+1") (varTeX hi)}$"
      | "to" => return s!"${familyTeX b "1" j}$"
      | _ => bad

/-- "none of X" and "each of X" take the singular, and a subject that is a family the plural. -/
partial def subjectNumber (as : Array Arg) (a : Arg) (num : Num) : RenderM Num := do
  let some x := as[0]? | return num
  let tx ← whnfR (← inferType x.e)
  let ta ← whnfR (← inferType a.e)
  if tx.isForall then return num
  match ta with
  | .forallE _ d _ _ => if ← isDefEq d tx then numberOf x.e else return .sg
  | _ => return num

partial def items (e : Expr) : RenderM String := do
  let mut out := "\\begin{gubbyitems}"
  let mut l := (unphrase e).2
  repeat
    match_expr l with
    | List.cons _ a r => out := out ++ "\\item " ++ endSentence (← sentence a); l := (unphrase r).2
    | List.nil _ => break
    | _ => notGubby l "a list of sentences"
  return out ++ "\\end{gubbyitems}"

partial def endSentence (s : String) : String :=
  if s.endsWith "}" && (s.splitOn "\\end{gubbyitems}").getLast! == "" then capitalize s else capitalize s ++ "."

end

end Gubby
