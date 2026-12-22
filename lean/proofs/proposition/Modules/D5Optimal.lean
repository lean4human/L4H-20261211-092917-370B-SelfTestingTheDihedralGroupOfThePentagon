import D5Witness

open scoped Matrix BigOperators

abbrev d5opA {dA dB : ℕ} (P : Fin 2 → d5measurement dA) (i : Fin 2) := @d5Left dA dB (d5obs (P i))
abbrev d5opB {dA dB : ℕ} (Q : Fin 2 → d5measurement dB) (i : Fin 2) := @d5Right dA dB (d5obs (Q i))

theorem d5opA_sq {dA dB : ℕ} (P : Fin 2 → d5measurement dA) (h : ∀ x,d5proj (P x)) (i : Fin 2) :
    @d5opA dA dB P i*d5opA P i=1 := by
  rw [←d5Left_mul,d5obs_sq (P i) (h i),d5Left_one]

theorem d5opB_sq {dA dB : ℕ} (Q : Fin 2 → d5measurement dB) (h : ∀ x,d5proj (Q x)) (i : Fin 2) :
    @d5opB dA dB Q i*d5opB Q i=1 := by
  rw [←d5Right_mul,d5obs_sq (Q i) (h i),d5Right_one]

theorem d5opA_norm {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA)
    (hψ : d5N ψ=1) (h : ∀ x,d5proj (P x)) (i : Fin 2) : d5N ((d5opA P i).mulVec ψ)=1 := by
  rw [d5N_involution _ (by rw [d5Left_adj,d5obs_adj (P i) (h i)]) (d5opA_sq P h i),hψ]

theorem d5opB_norm {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (Q : Fin 2 → d5measurement dB)
    (hψ : d5N ψ=1) (h : ∀ x,d5proj (Q x)) (i : Fin 2) : d5N ((d5opB Q i).mulVec ψ)=1 := by
  rw [d5N_involution _ (by rw [d5Right_adj,d5obs_adj (Q i) (h i)]) (d5opB_sq Q h i),hψ]

noncomputable def d5scoreMax : ℝ := 1/2+(d5g+1)/(2*(3+d5t))

theorem d5score_le {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA)
    (Q : Fin 2 → d5measurement dB) (h : d5valid ψ P Q) : d5score ψ P Q ≤ d5scoreMax := by
  rw [d5score_eq ψ P Q h,d5scoreMax]
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by linarith [d5t_pos])
  exact d5C_le _ _ _ _ (d5opA_norm ψ P h.1 h.2.1 0) (d5opA_norm ψ P h.1 h.2.1 1)
    (d5opB_norm ψ Q h.1 h.2.2 0) (d5opB_norm ψ Q h.1 h.2.2 1)

theorem d5witness_ops : @d5opA 2 2 d5P 0=d5Left d5A0 ∧ @d5opA 2 2 d5P 1=d5Left d5A1 ∧
    @d5opB 2 2 d5Q 0=d5Right d5B0 ∧ @d5opB 2 2 d5Q 1=d5Right d5B1 := by
  norm_num [d5opA,d5opB,d5P,d5Q,d5project_obs,d5select]

theorem d5witness_score : d5score d5psi d5P d5Q=d5scoreMax := by
  have h := d5witness_valid
  have hr : (d5opA d5P 0).mulVec d5psi+(d5opA d5P 1).mulVec d5psi=(d5g:ℂ) • (d5opB d5Q 0).mulVec d5psi ∧
    (d5opA d5P 0).mulVec d5psi-(d5t:ℂ) • (d5opA d5P 1).mulVec d5psi=(d5opB d5Q 1).mulVec d5psi := by
    rw [d5witness_ops.1,d5witness_ops.2.1,d5witness_ops.2.2.1,d5witness_ops.2.2.2]
    exact d5witness_residuals
  have hc := d5attains_from_residuals _ _ _ _ (d5opA_norm d5psi d5P h.1 h.2.1 0)
    (d5opA_norm d5psi d5P h.1 h.2.1 1) (d5opB_norm d5psi d5Q h.1 h.2.2 0)
    (d5opB_norm d5psi d5Q h.1 h.2.2 1) hr.1 hr.2
  rw [d5score_eq d5psi d5P d5Q h,d5scoreMax,hc]

def d5optimal {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA)
    (Q : Fin 2 → d5measurement dB) : Prop := d5valid ψ P Q ∧
  ∀ (eA eB : ℕ) (φ : Fin eA × Fin eB → ℂ) (P' : Fin 2 → d5measurement eA)
      (Q' : Fin 2 → d5measurement eB), d5valid φ P' Q' → d5score φ P' Q' ≤ d5score ψ P Q

theorem d5witness_optimal : d5optimal d5psi d5P d5Q := by
  refine ⟨d5witness_valid,?_⟩
  intro eA eB φ P' Q' h
  rw [d5witness_score]
  exact d5score_le φ P' Q' h

theorem d5optimal_score {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA)
    (Q : Fin 2 → d5measurement dB) (h : d5optimal ψ P Q) : d5score ψ P Q=d5scoreMax := by
  apply le_antisymm (d5score_le ψ P Q h.1)
  rw [←d5witness_score]
  exact h.2 2 2 d5psi d5P d5Q d5witness_valid

theorem d5optimal_fifth {dA dB : ℕ} (ψ : Fin dA × Fin dB → ℂ) (P : Fin 2 → d5measurement dA)
    (Q : Fin 2 → d5measurement dB) (h : d5optimal ψ P Q) :
    ((d5opA P 0*d5opA P 1)^5).mulVec ψ=ψ ∧ ((d5opB Q 0*d5opB Q 1)^5).mulVec ψ=ψ := by
  have hs := d5optimal_score ψ P Q h
  rw [d5score_eq ψ P Q h.1,d5scoreMax] at hs
  have hd : 2*(3+d5t) ≠ 0 := by linarith [d5t_pos]
  have hc := add_left_cancel hs
  have he := (div_left_inj' hd).mp hc
  have hr := d5relations _ _ _ _ (d5opA_norm ψ P h.1.1 h.1.2.1 0)
    (d5opA_norm ψ P h.1.1 h.1.2.1 1) (d5opB_norm ψ Q h.1.1 h.1.2.2 0)
    (d5opB_norm ψ Q h.1.1 h.1.2.2 1) he
  refine ⟨d5fifth_from_matching _ _ _ ψ (d5opA_sq P h.1.2.1 0) (d5opA_sq P h.1.2.1 1)
    (d5opB_sq Q h.1.2.2 0) (d5commute _ _) (d5commute _ _) hr.1,
    d5fifth_from_matching _ _ _ ψ (d5opB_sq Q h.1.2.2 0) (d5opB_sq Q h.1.2.2 1)
    (d5opA_sq P h.1.2.1 0) (d5commute _ _).symm (d5commute _ _).symm hr.2.2.1⟩
