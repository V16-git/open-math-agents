import OMAStatements.S_oeis_a118740

open OMA.S_oeis_a118740

private theorem key (b x : ℕ) (hx : x < 11 * 10 ^ b) : rotate x < 10 * 10 ^ b := by
  rcases x.eq_zero_or_pos with rfl | h0
  · simp [rotate]
  have h1 := Nat.pow_log_le_self 10 h0.ne'
  have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 10) x
  rw [pow_succ'] at h2
  unfold rotate
  rcases le_or_gt (Nat.log 10 x) b with h | h
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 10) h
    have := Nat.mod_lt x (by positivity : 0 < 10 ^ Nat.log 10 x)
    have := (Nat.div_lt_iff_lt_mul (by positivity)).2 h2
    dsimp only
    omega
  · have := Nat.pow_le_pow_right (by norm_num : 0 < 10) h
    rw [pow_succ] at this
    dsimp only
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega

private theorem bound (n k : ℕ) : L n k < 11 * 10 ^ (Nat.log 10 n + 1) := by
  have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 10) n
  induction k with
  | zero => show 1 < _; exact Nat.lt_of_lt_of_le (by norm_num) (Nat.le_mul_of_pos_right _ (by positivity))
  | succ k ih => have := key _ _ ih; simp only [L]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a118740.main := by
  intro n _
  obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite
    fun k => (⟨L n k, bound n k⟩ : Fin (11 * 10 ^ (Nat.log 10 n + 1)))
  replace h := congrArg Fin.val h
  wlog hl : a < b generalizing a b
  · exact this b a hab.symm h.symm (by omega)
  refine ⟨a, b - a, by omega, fun t ht => ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction t with
  | zero => simpa [Nat.add_sub_of_le hl.le] using h.symm
  | succ t ih => rw [show a + (t + 1) + (b - a) = a + t + (b - a) + 1 by omega, ← Nat.add_assoc]; simp only [L, ih]
