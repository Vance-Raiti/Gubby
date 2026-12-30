import Gubby.Phrasings
/-!
The part of the language state (L1) that Lean's environment does not hold by itself: the symbols, with their term
wordings, and the accepted blocks. The context `K` is Lean's local context.
-/
open Lean Meta

namespace Gubby

/-- A term wording in words: a term form and a name, in the singular and the plural. -/
structure Wording where
  form : Name
  sg : String
  pl : String
  deriving Inhabited, Repr

/-- A symbol (L2). `decl` is its Lean constant, whose explicit arguments are the symbol's. For a predicate the last
of them is the subject. -/
structure Symbol where
  decl : Name
  cat : Cat
  wording? : Option Wording
  /-- The notation, in LaTeX, where `⟨x⟩` is the slot of the argument named `x`. -/
  notation? : Option String
  args : Array Name
  /-- Further term wordings, given in apposition (S2). -/
  more : Array Wording := #[]
  /-- The Lean predicate that states what an occurrence presupposes (M9). -/
  pres? : Option Name := none
  /-- The block that defines it. -/
  block : Name
  deriving Inhabited

initialize symbolExt : SimplePersistentEnvExtension Symbol (NameMap Symbol) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m s => m.insert s.decl s
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m s => m.insert s.decl s) m) {} }

def symbol? (env : Environment) (n : Name) : Option Symbol := (symbolExt.getState env).find? n

/-- An assumption: an obligation taken as a hypothesis, or one that another assumption makes provable. -/
structure Assumption where
  name : Name
  prop : Expr
  tex : String
  deriving Inhabited

structure Block where
  name : Name
  kind : String
  title : String
  tex : String
  assumptions : Array Assumption
  /-- The blocks whose symbols or results it uses. -/
  uses : Array Name
  deriving Inhabited

initialize blockExt : SimplePersistentEnvExtension Block (NameMap Block) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m b => m.insert b.name b
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m b => m.insert b.name b) m) {} }

def block? (env : Environment) (n : Name) : Option Block := (blockExt.getState env).find? n

/-- The results: the Lean theorem, and the block that states it. -/
initialize resultExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m r => m.insert r.1 r.2
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m r => m.insert r.1 r.2) m) {} }

/-- A listed order in which blocks are shown. -/
structure Display where
  title : String
  blocks : Array Name
  deriving Inhabited

initialize displayExt : SimplePersistentEnvExtension Display (Array Display) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun as => as.foldl (· ++ ·) #[] }

/-- Rules of inference (S7), and the types of the values of functions, for the fixed automation. -/
initialize gubbySimp : SimpExtension ← registerSimpAttr `gubby "facts that Gubby's automation uses for obligations"

end Gubby
