import Target

open PowerSeries

lemma reduceThree (A : PowerSeries ℤ) (h : A = (1-X)^3 * A.subst (X^2)) (k : ℕ) :
    Int.ModEq 3 (coeff k A)
      ((if 2 ∣ k then coeff (k/2) A else 0) -
       (if 3 ≤ k then if 2 ∣ k-3 then coeff ((k-3)/2) A else 0 else 0)) := by
  let B := A.subst (X^2 : PowerSeries ℤ)
  have t : A = B - X^3 * B + 3 * ((X^2 - X) * B) := by
    calc
      A = (1-X)^3 * B := h
      _ = _ := by ring
  have e := congrArg (coeff k) t
  rw [map_add,map_sub,coeff_X_pow_mul',show (3 : PowerSeries ℤ) = C 3 by simp,
    coeff_C_mul] at e
  unfold B at e
  simp only [coeff_subst_X_pow (by decide : 2 ≠ 0)] at e
  simp only [Algebra.algebraMap_self_apply] at e
  rw [e,Int.modEq_iff_dvd]
  exact ⟨-coeff k ((X^2-X)*B),by unfold B; ring⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro A h0 h n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · subst n
      simp [coeff_zero_eq_constantCoeff,h0]
    let m := n / 2
    have lm : m < n := by unfold m; omega
    have prev := ih m lm
    have e := reduceThree A h (3*n)
    have hn : 3 ≤ 3*n := by omega
    rw [ite_eq_left hn] at e
    by_cases p : 2 ∣ n
    · rw [ite_eq_left (by omega),ite_eq_right (by omega),sub_zero,
        show 3*n/2 = 3*m by unfold m; omega] at e
      have dig : Nat.digits 2 n = 0 :: Nat.digits 2 m := by
        rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n)]
        rw [Nat.mod_eq_zero_of_dvd p]
      rw [dig]
      simpa using e.trans prev
    · rw [ite_eq_right (by omega),ite_eq_left (by omega),zero_sub,
        show (3*n-3)/2 = 3*m by unfold m; omega] at e
      have dig : Nat.digits 2 n = 1 :: Nat.digits 2 m := by
        rw [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < n)]
        rw [show n%2 = 1 by omega]
      rw [dig]
      apply (e.trans prev.neg).trans
      rw [Int.modEq_iff_dvd]
      simp only [List.count_cons_self,Int.ofNat_eq_natCast]
      generalize (Nat.digits 2 m).count 1 = c
      rw [Nat.add_mod c 1 2]
      rcases (show c % 2 = 0 ∨ c % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
