import Gubby.Commands
/-! Export of accepted blocks to LaTeX. -/
open Lean

namespace Gubby

def preamble : String := r##"\documentclass[11pt]{article}
\usepackage[margin=1in]{geometry}
\usepackage{amsmath,amssymb,enumitem}
\usepackage[hidelinks]{hyperref}
\setlength{\parindent}{0pt}\setlength{\parskip}{4pt}\emergencystretch=3em
\newcommand{\gubbylink}[2]{\hyperlink{#1}{#2}}
% {kind}{title}{name}
\newenvironment{gubbyblock}[3]{\par\addvspace{10pt}\hypertarget{#3}{}\textsc{#1}%
  \if\relax\detokenize{#2}\relax\else\ (#2)\fi.\par}{\par}
\newenvironment{gubbyproof}{\par\textit{Proof.}\par}{\par\hfill$\square$\par}
\newenvironment{gubbyclauses}{\begin{enumerate}[nosep]}{\end{enumerate}}
\newenvironment{gubbyitems}{\begin{itemize}[nosep]}{\end{itemize}}
\newenvironment{gubbyhypotheses}{\par\textit{Taken as hypotheses, without proof:}\begin{itemize}[nosep]}{\end{itemize}}
"##

/-- The hypotheses of a block, and of the blocks that define what it uses. -/
partial def hypotheses (env : Environment) (n : Name) : StateM NameSet (Array Assumption) := do
  if (← get).contains n then return #[]
  modify (·.insert n)
  let some b := block? env n | return #[]
  let mut out := b.assumptions
  for u in b.uses do out := out ++ (← hypotheses env u)
  return out

def blockTeX (env : Environment) (b : Block) : String :=
  let hs := ((hypotheses env b.name).run {}).1
  let hs := if hs.isEmpty then "" else
    "\\begin{gubbyhypotheses}" ++ String.join (hs.toList.map fun h => "\n\\item " ++ capitalize h.tex ++ ".") ++
      "\n\\end{gubbyhypotheses}\n"
  envName b.kind b.title b.name.toString ++ "\n" ++ (b.tex.replace "\n\\begin{gubbyproof}" ("\n" ++ hs ++ "\\begin{gubbyproof}")) ++
    (if (b.tex.splitOn "\n\\begin{gubbyproof}").length > 1 then "" else hs) ++ "\\end{gubbyblock}\n"

/-- The document that the listed orders of display give. -/
def document (env : Environment) : Except String String := do
  let mut out := preamble ++ "\\begin{document}\n"
  let mut seen : NameSet := {}
  for d in displayExt.getState env do
    out := out ++ "\n\\section{" ++ d.title ++ "}\n"
    for n in d.blocks do
      if seen.contains n then throw s!"the block '{n}' is displayed twice"
      seen := seen.insert n
      let some b := block? env n | throw s!"there is no accepted block '{n}'"
      out := out ++ "\n" ++ blockTeX env b
  return out ++ "\\end{document}\n"

end Gubby
