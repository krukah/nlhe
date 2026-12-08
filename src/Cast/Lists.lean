import Mccfr.Weights
import Compute.Rules
namespace Compute

variable
  {E    : Type}
  {X    : Type*}
  [Fintype X]
  {list : List E}
  {code : X → E}

/-- A list holds each value of `code` once and nothing else: a sum over the list is the sum over `X`. -/
def
  Lists
    (list : List E)
    (code : X → E)
  :
    Prop
  :=
    ∀ term : E → ℝ, (list.map term).sum = ∑ x, term (code x)

/-- A rational sum over a list, cast, is the real sum over what it lists. -/
theorem
  cast_sum
    (lists : Lists list code)
    (term  : E → Rat)
  :
    ((sum list term : Rat) : ℝ) = ∑ x, (term (code x) : ℝ)
  :=
    by
    rw [
      sum,
      Rat.cast_list_sum,
      List.map_map
    ]
    exact lists fun e => (term e : ℝ)

/-- A list is as long as what it lists is many. -/
theorem
  length_eq_card
    (lists : Lists list code)
  :
    (list.length : ℝ) = Fintype.card X
  :=
    by
    simpa using lists fun _ => 1

/-- A list holds every value it lists. -/
theorem
  mem_of_lists
    (lists : Lists list code)
    (x     : X)
  :
    code x ∈ list
  :=
    by
    classical
    have total := lists fun e => if e ∈ list then (0 : ℝ) else 1
    rw [
      List.sum_eq_zero (by simp),
      eq_comm,
      Fintype.sum_eq_zero_iff_of_nonneg fun _ => by positivity
    ] at total
    simpa using congrFun total x

end Compute
