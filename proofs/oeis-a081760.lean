import OMAStatements.S_oeis_a081760

open OMA.S_oeis_a081760 Metric

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a081760.main) := by
  let f := fun z : ℂ => (1 - z)⁻¹
  have hR : R f = 0 := by
    rw [R, csSup_of_not_bddAbove, Real.sSup_empty]
    rintro ⟨b, hb⟩
    have h0 := abs_nonneg b
    have := @hb (|b| + 1) ⟨by positivity, ((|b| + 2 : ℝ) : ℂ), fun w hw => ?_⟩
    · linarith [le_abs_self b]
    have hre := (abs_le.1 (Complex.abs_re_le_norm (w - ((|b| + 2 : ℝ) : ℂ)))).1
    rw [mem_ball, dist_eq_norm] at hw
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    have h1 : 1 < w.re := by linarith
    have hw0 : w ≠ 0 := by rintro rfl; norm_num at h1
    have : ‖w - 1‖ ^ 2 < ‖w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]; simp; linarith
    refine ⟨(w - 1) / w, ?_, ?_⟩
    · simpa [D, norm_div] using (div_lt_one (norm_pos_iff.2 hw0)).2
        (by nlinarith [norm_nonneg (w - 1), norm_nonneg w])
    · simp [f, one_sub_div hw0]
  have : landau ≤ 0 := csInf_le ⟨0, by rintro _ ⟨g, -, -, rfl⟩; exact Real.sSup_nonneg fun r h => h.1⟩
    ⟨f, DifferentiableOn.inv (by fun_prop) fun z hz h => by
      obtain rfl := sub_eq_zero.1 h; simp [D] at hz,
     (((hasDerivAt_id (0 : ℂ)).const_sub 1).inv (by norm_num)).deriv.trans (by norm_num), hR.symm⟩
  intro he
  rw [he] at this
  exact (not_lt_of_ge this) (by positivity)
