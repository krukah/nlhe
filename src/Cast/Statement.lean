import Mccfr.Compute.CfrVanilla

namespace Compute

/-- **Headline.** Exact CFR over the rationals computes the library's CFR, on any game.

[Zinkevich et al. 2007]. When a rational program's infosets and menus are the library's (`lawful`) and its tree
stands for the game (`same`), the memory `Compute.cfrVanilla` computes, cast to the reals, is `extensive.cfrVanilla`, in
regret and in weight, at every action of every infoset, after any number of epochs. `Compute.cfrVanilla` is a program
over `ℚ` with no Mathlib in it; `lake exe kuhn`, `leduc` and `rps` run it. -/
theorem
  cfr_vanilla_exact
    {I         : Type}
    {E         : Type}
    {P         : Type}
    [Nonempty E]
    [Info I E P]
    [DecidableEq E]
    {rules     : Compute.Rules I E P}
    {tree      : Compute.Tree I E P}
    {extensive : Extensive I}
    (lawful    : rules.Lawful extensive.past)
    (same      : tree.game = extensive.game)
    (epochs    : ℕ)
  :
    let exact := Compute.cfrVanilla rules tree epochs
    let real  := extensive.cfrVanilla epochs
    exact.Casts real
  :=
    Compute.casts_cfrVanilla lawful same epochs

end Compute
