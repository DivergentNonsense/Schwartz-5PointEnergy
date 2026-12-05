module

public import FivePointEnergy.Tasks.G1.Task_G1_7.Rows
public import FivePointEnergy.Tasks.G1.Task_G1_7.Intervals

/-! Coverage of a chain of adjacent closed exponent cells. -/

@[expose] public section

namespace FivePointEnergy.Tasks.G1.Task_G1_7.Certificate

def lastEndpoint (a : Endpoint) : List Endpoint → Endpoint
  | [] => a
  | b :: bs => lastEndpoint b bs

def chainCheck (a : Endpoint) : List Endpoint → Bool
  | [] => a.check
  | b :: bs => a.check && ((rowTable.toList.all fun r => rowCheck r a b) && chainCheck b bs)

private theorem chainCheck_first {a : Endpoint} {bs : List Endpoint} (h : chainCheck a bs = true) :
    a.check = true := by
  cases bs with
  | nil => exact h
  | cons b rest => exact (Bool.and_eq_true_iff.mp h).1

theorem chainCheck_sound {a : Endpoint} {bs : List Endpoint} (h : chainCheck a bs = true)
    (hne : bs ≠ []) {r : Row} (hr : r ∈ rowTable.toList) {s : ℝ}
    (hs : s ∈ Set.Icc a.s (lastEndpoint a bs).s) : 0 < r.eval s := by
  induction bs generalizing a with
  | nil => exact (hne rfl).elim
  | cons b rest ih =>
    have ha := chainCheck_first h
    have ⟨hrows, hrest⟩ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2)
    by_cases hab : s ≤ b.s
    · exact rowCheck_sound ha (chainCheck_first hrest) (List.all_eq_true.mp hrows r hr) ⟨hs.1, hab⟩
    · have hrest_ne : rest ≠ [] := by
        intro he
        subst rest
        exact hab hs.2
      exact ih hrest hrest_ne ⟨(lt_of_not_ge hab).le, hs.2⟩

end FivePointEnergy.Tasks.G1.Task_G1_7.Certificate
