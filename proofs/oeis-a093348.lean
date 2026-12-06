import OMAStatements.S_oeis_a093348
import Mathlib
open OMA.S_oeis_a093348

def G (m N : ℕ) : ℕ := ∑ k ∈ Finset.range N, 4 * 5 ^ k * (m / 5 ^ (k + 1) % 2)
lemma S1 (m N M : ℕ) (hm : m < 5 ^ (N + 1)) (h : N ≤ M) : G m M = G m N := by
  induction M, h using Nat.le_induction with
  | base => rfl
  | succ M _ ih =>
    unfold G at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.div_eq_of_lt (hm.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp
lemma S3 (j : ℕ) : ∑ k ∈ Finset.range j, 4 * 5 ^ k + 1 = 5 ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, pow_succ]; omega
lemma S4 (m j : ℕ) : G (m + 5 ^ j) j + G m j + 1 = 5 ^ j := by
  unfold G
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [← S3 j]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← mul_add, mul_eq_left₀ (by positivity), ← Nat.sub_add_cancel (Finset.mem_range.1 hk : k + 1 ≤ j), pow_add 5 (j - (k + 1)), Nat.add_mul_div_right _ _ (by positivity)]
  have : 5 ^ (j - (k + 1)) % 2 = 1 := by simp [Nat.pow_mod]
  simp only [Nat.succ_eq_add_one] at *
  omega
lemma S5 (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) = 5 ^ Nat.log 5 n - a (n - 5 ^ Nat.log 5 n + 1) := by
  rw [a, dif_neg (by omega), show n + 1 - 1 = n by omega]
  congr 2
  have := Nat.pow_log_le_self 5 (show n ≠ 0 by omega)
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a093348.main := by
  have key : ∀ n M, n < 5 ^ (M + 1) → a (n + 1) = ((n % 2 + G n M : ℕ) : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro M hM
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [a, dif_pos le_rfl]
        simp [G]
      set j := Nat.log 5 n with hj
      have hle : 5 ^ j ≤ n := Nat.pow_log_le_self 5 (by omega)
      have hlt : n < 5 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
      have : j < M + 1 := Nat.log_lt_of_lt_pow (by omega) hM
      obtain ⟨m, hm⟩ : ∃ m, n = m + 5 ^ j := ⟨n - 5 ^ j, by omega⟩
      have := Nat.one_le_pow j 5 (by norm_num)
      have : 5 ^ j % 2 = 1 := by simp [Nat.pow_mod]
      have := S4 m j
      rw [← hm] at this
      have h : ((n % 2 + G n j + (m % 2 + G m j) : ℕ) : ℤ) = 5 ^ j := by exact_mod_cast (by omega : n % 2 + G n j + (m % 2 + G m j) = 5 ^ j)
      rw [S5 _ hpos, ← hj, show n - 5 ^ j = m by omega, ih m (by omega) j (by omega), S1 _ j M hlt (by omega)]
      push_cast at h ⊢
      linarith
  intro n
  exact key n (n + 1) (by have := Nat.lt_pow_self (n := n + 1 + 1) (by norm_num : 1 < 5); omega)
