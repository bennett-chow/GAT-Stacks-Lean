/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.LocalParametricStability
import RicciFlow.Analysis.ODE.ParametricTangentContinuity
import RicciFlow.Topology.UniformSpace.LocalFamilyConvergence
import DifferentialGeometry.Analysis.ODE.Flow.GlobalSliceSmoothness

/-! Continuous initial-data jets of actual solution families on common open domains. -/
noncomputable section
open Filter Metric Set Topology
open scoped ContDiff
open DifferentialGeometry.Analysis.ODE.Flow

namespace ParametricODE

private theorem solution_uniform_zero
    {P W X : Type*} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set W} {J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hJ : IsOpen J) (hV : IsOpen V)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hI : Icc t₀ t₁ ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hγ : ∀ p w, w ∈ A → γ p w t₀ = a p w ∧
      IsIntegralCurveOn (γ p w) (v p) (Icc t₀ t₁))
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ Icc t₀ t₁, γ p w t ∈ V)
    (p₀ : P) {K : Set W} (hK : IsCompact K) (hKA : K ⊆ A) :
    TendstoUniformlyOn (fun p (q : W × ℝ) => γ p q.1 q.2)
      (Function.uncurry (γ p₀)) (𝓝 p₀) (K ×ˢ Icc t₀ t₁) := by
  have hv : ContinuousOn (fun q : P × (ℝ × X) => v q.1 q.2.1 q.2.2)
      (univ ×ˢ (J ×ˢ V)) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply, Function.uncurry_def] using
      (continuous_eval_const (0 : Fin 0 → ℝ × X)).comp_continuousOn (hvj 0)
  have hd : ContinuousOn (fun q : P × (ℝ × X) =>
      fderiv ℝ (Function.uncurry (v q.1)) q.2) (univ ×ˢ (J ×ˢ V)) := by
    apply ((continuousMultilinearCurryFin1 ℝ (ℝ × X) X).continuous.comp_continuousOn
      (hvj 1)).congr
    intro q _
    apply ContinuousLinearMap.ext
    intro z
    simp
  have ha : ContinuousOn (Function.uncurry a) (univ ×ˢ A) := by
    simpa only [Function.comp_def, iteratedFDeriv_zero_apply, Function.uncurry_def] using
      (continuous_eval_const (0 : Fin 0 → W)).comp_continuousOn (haj 0)
  have hinit : TendstoUniformlyOn (fun p w => γ p w t₀) (fun w => γ p₀ w t₀)
      (𝓝 p₀) K := by
    have hc := LocalFamilyConvergence.tendstoUniformlyOn_of_continuousOn (p := p₀)
      (isOpen_univ.prod hA) ha hK (fun w hw => ⟨mem_univ _, hKA hw⟩)
    rw [Metric.tendstoUniformlyOn_iff] at hc ⊢
    intro ε hε
    filter_upwards [hc ε hε] with p hp
    intro w hw
    rw [(hγ p₀ w (hKA hw)).1, (hγ p w (hKA hw)).1]
    exact hp w hw
  refine (integralCurve_tendstoUniformlyOn_of_local_compact hJ hV ht hI
    (fun p q hq => ((hvs p).contDiffAt ((hJ.prod hV).mem_nhds hq)).differentiableAt
      (by simp)) ((hvs p₀).of_le (by simp)) ?_ ?_ hK
    (fun p w hw => (hγ p w (hKA hw)).2)
    (fun w hw => (hγ p₀ w (hKA hw)).2) ?_
    (fun w hw => hstay p₀ w (hKA hw)) hinit).1
  · intro C hC hCV
    exact LocalFamilyConvergence.tendstoUniformlyOn_of_continuousOn
      (isOpen_univ.prod (hJ.prod hV)) hv hC (fun q hq => ⟨mem_univ _, hCV hq⟩)
  · intro C hC hCV
    exact LocalFamilyConvergence.tendstoUniformlyOn_of_continuousOn
      (isOpen_univ.prod (hJ.prod hV)) hd hC (fun q hq => ⟨mem_univ _, hCV hq⟩)
  · exact (contDiffOn_solutionFamily_of_stays hJ hV (hvs p₀) hA hI
      (has p₀) (hγ p₀) (hstay p₀)).continuousOn.mono (prod_mono hKA Subset.rfl)

universe u v

/-- Every initial-data jet converges uniformly on compact initial sets
and the same time interval. -/
theorem tendstoUniformlyOn_iteratedFDeriv_solution
    {P : Type v} {W : Type u} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (m : ℕ) {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set W} {J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hJ : IsOpen J) (hV : IsOpen V)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hI : Icc t₀ t₁ ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hγ : ∀ p w, w ∈ A → γ p w t₀ = a p w ∧
      IsIntegralCurveOn (γ p w) (v p) (Icc t₀ t₁))
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ Icc t₀ t₁, γ p w t ∈ V)
    (p₀ : P) {K : Set W} (hK : IsCompact K) (hKA : K ⊆ A) :
    TendstoUniformlyOn
      (fun p (q : W × ℝ) => iteratedFDeriv ℝ m (fun w => γ p w q.2) q.1)
      (fun q => iteratedFDeriv ℝ m (fun w => γ p₀ w q.2) q.1) (𝓝 p₀) (K ×ˢ Icc t₀ t₁) := by
  induction m generalizing X with
  | zero =>
      have hzero := solution_uniform_zero hA hJ hV ht hI hvs hvj has haj hγ hstay p₀ hK hKA
      rw [Metric.tendstoUniformlyOn_iff] at hzero ⊢
      intro ε hε
      filter_upwards [hzero ε hε] with n hn
      intro q hq
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
        LinearIsometryEquiv.dist_map, Function.uncurry_def] using hn q hq
  | succ m ih =>
      let Vtan : Set (X × (W →L[ℝ] X)) := V ×ˢ Set.univ
      have hVtan : IsOpen Vtan := hV.prod isOpen_univ
      have hvTan_cd : ∀ p, ContDiffOn ℝ ∞
          (Function.uncurry (paramTangentVF W (v p))) (J ×ˢ Vtan) :=
        fun p => paramTangentVF_contDiffOn hJ hV (hvs p)
      have hvTan_j := continuousOn_iteratedFDeriv_paramTangentVF W hJ hV hvs hvj
      have haTan_cd : ∀ p, ContDiffOn ℝ ∞ (paramTangentInitial (a p)) A :=
        fun p => paramTangentInitial_contDiffOn hA (has p)
      have haTan_j := continuousOn_iteratedFDeriv_paramTangentInitial hA has haj
      have hγTan : ∀ p w, w ∈ A →
          paramTangentCurve (γ p) w t₀ = paramTangentInitial (a p) w ∧
            IsIntegralCurveOn (paramTangentCurve (γ p) w)
              (paramTangentVF W (v p)) (Icc t₀ t₁) :=
        fun p => paramTangentCurve_initial_isIntegralCurveOn hA hJ hV ht hI
          (hvs p) (has p) (hγ p) (hstay p)
      have hTan := ih hVtan hvTan_cd hvTan_j haTan_cd haTan_j hγTan
        (fun p w hw t ht => ⟨hstay p w hw t ht, mem_univ _⟩)
      have hγJoint : ∀ n, ContDiffOn ℝ ∞
          (Function.uncurry (γ n)) (A ×ˢ Icc t₀ t₁) := fun n =>
        DifferentialGeometry.Analysis.ODE.Flow.contDiffOn_solutionFamily_of_stays
          hJ hV (hvs n) hA hI (has n) (hγ n) (hstay n)
      have hγInfJoint : ContDiffOn ℝ ∞
          (Function.uncurry (γ p₀)) (A ×ˢ Icc t₀ t₁) :=
        DifferentialGeometry.Analysis.ODE.Flow.contDiffOn_solutionFamily_of_stays
          hJ hV (hvs p₀) hA hI (has p₀) (hγ p₀) (hstay p₀)
      have hγSlice : ∀ n t, t ∈ Icc t₀ t₁ →
          ContDiffOn ℝ ∞ (fun p => γ n p t) A := by
        intro n t ht
        exact (hγJoint n).comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun p hp => ⟨hp, ht⟩)
      have hγInfSlice : ∀ t, t ∈ Icc t₀ t₁ →
          ContDiffOn ℝ ∞ (fun p => (γ p₀) p t) A := by
        intro t ht
        exact hγInfJoint.comp
          (contDiff_id.prodMk contDiff_const).contDiffOn
          (fun p hp => ⟨hp, ht⟩)
      have hDγSlice : ∀ n t, t ∈ Icc t₀ t₁ →
          ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun q => γ n q t) p) A :=
        fun n t ht => (hγSlice n t ht).fderiv_of_isOpen hA
          (by exact_mod_cast le_top)
      have hDγInfSlice : ∀ t, t ∈ Icc t₀ t₁ →
          ContDiffOn ℝ ∞ (fun p => fderiv ℝ (fun q => (γ p₀) q t) p) A :=
        fun t ht => (hγInfSlice t ht).fderiv_of_isOpen hA
          (by exact_mod_cast le_top)
      rw [Metric.tendstoUniformlyOn_iff] at hTan ⊢
      intro ε hε
      filter_upwards [hTan ε hε] with n hn
      intro q hq
      have hpair := hn q hq
      have hstageEq :
          iteratedFDeriv ℝ m
              (fun p => DifferentialGeometry.Analysis.ODE.Flow.paramTangentCurve
                (γ n) p q.2) q.1 =
            (iteratedFDeriv ℝ m (fun p => γ n p q.2) q.1).prod
              (iteratedFDeriv ℝ m
                (fun p => fderiv ℝ (fun z => γ n z q.2) p) q.1) := by
        simpa only [DifferentialGeometry.Analysis.ODE.Flow.paramTangentCurve] using
          iteratedFDeriv_prodMk
            (((hγSlice n q.2 hq.2).contDiffAt (hA.mem_nhds (hKA hq.1))).of_le
              (by exact_mod_cast le_top))
            (((hDγSlice n q.2 hq.2).contDiffAt (hA.mem_nhds (hKA hq.1))).of_le
              (by exact_mod_cast le_top)) le_rfl
      have hlimitEq :
          iteratedFDeriv ℝ m
              (fun p => DifferentialGeometry.Analysis.ODE.Flow.paramTangentCurve
                (γ p₀) p q.2) q.1 =
            (iteratedFDeriv ℝ m (fun p => (γ p₀) p q.2) q.1).prod
              (iteratedFDeriv ℝ m
                (fun p => fderiv ℝ (fun z => (γ p₀) z q.2) p) q.1) := by
        simpa only [DifferentialGeometry.Analysis.ODE.Flow.paramTangentCurve] using
          iteratedFDeriv_prodMk
            (((hγInfSlice q.2 hq.2).contDiffAt (hA.mem_nhds (hKA hq.1))).of_le
              (by exact_mod_cast le_top))
            (((hDγInfSlice q.2 hq.2).contDiffAt (hA.mem_nhds (hKA hq.1))).of_le
              (by exact_mod_cast le_top)) le_rfl
      have hsecond :
          dist
              (iteratedFDeriv ℝ m
                (fun p => fderiv ℝ (fun z => (γ p₀) z q.2) p) q.1)
              (iteratedFDeriv ℝ m
                (fun p => fderiv ℝ (fun z => γ n z q.2) p) q.1) < ε := by
        rw [hlimitEq, hstageEq] at hpair
        have hsub :
            (iteratedFDeriv ℝ m (fun p => (γ p₀) p q.2) q.1).prod
                  (iteratedFDeriv ℝ m
                    (fun p => fderiv ℝ (fun z => (γ p₀) z q.2) p) q.1) -
                (iteratedFDeriv ℝ m (fun p => γ n p q.2) q.1).prod
                  (iteratedFDeriv ℝ m
                    (fun p => fderiv ℝ (fun z => γ n z q.2) p) q.1) =
              ((iteratedFDeriv ℝ m (fun p => (γ p₀) p q.2) q.1) -
                  iteratedFDeriv ℝ m (fun p => γ n p q.2) q.1).prod
                ((iteratedFDeriv ℝ m
                    (fun p => fderiv ℝ (fun z => (γ p₀) z q.2) p) q.1) -
                  iteratedFDeriv ℝ m
                    (fun p => fderiv ℝ (fun z => γ n z q.2) p) q.1) := by
          apply ContinuousMultilinearMap.ext
          intro z
          rfl
        have hpair' :
            max
                ‖iteratedFDeriv ℝ m (fun p => (γ p₀) p q.2) q.1 -
                  iteratedFDeriv ℝ m (fun p => γ n p q.2) q.1‖
                ‖iteratedFDeriv ℝ m
                    (fun p => fderiv ℝ (fun z => (γ p₀) z q.2) p) q.1 -
                  iteratedFDeriv ℝ m
                    (fun p => fderiv ℝ (fun z => γ n z q.2) p) q.1‖ < ε := by
          simpa only [dist_eq_norm, hsub, ContinuousMultilinearMap.opNorm_prod] using hpair
        refine lt_of_le_of_lt (le_max_right
          (dist (iteratedFDeriv ℝ m (fun p => (γ p₀) p q.2) q.1)
            (iteratedFDeriv ℝ m (fun p => γ n p q.2) q.1))
          (dist
            (iteratedFDeriv ℝ m
              (fun p => fderiv ℝ (fun z => (γ p₀) z q.2) p) q.1)
            (iteratedFDeriv ℝ m
              (fun p => fderiv ℝ (fun z => γ n z q.2) p) q.1))) ?_
        simpa only [dist_eq_norm] using hpair'
      simpa only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
        LinearIsometryEquiv.dist_map] using hsecond


/-- Every initial-data derivative of an actual fixed-time solution is jointly continuous. -/
theorem continuousOn_iteratedFDeriv_solution_endpoint
    {P : Type v} {W : Type u} [TopologicalSpace P]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (m : ℕ) {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : Set W} {J : Set ℝ} {V : Set X}
    (hA : IsOpen A) (hJ : IsOpen J) (hV : IsOpen V)
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (hI : Icc t₀ t₁ ⊆ J)
    {v : P → ℝ → X → X}
    (hvs : ∀ p, ContDiffOn ℝ ∞ (Function.uncurry (v p)) (J ×ˢ V))
    (hvj : ∀ j, ContinuousOn
      (fun q : P × (ℝ × X) => iteratedFDeriv ℝ j (Function.uncurry (v q.1)) q.2)
      (univ ×ˢ (J ×ˢ V)))
    {a : P → W → X} (has : ∀ p, ContDiffOn ℝ ∞ (a p) A)
    (haj : ∀ j, ContinuousOn (fun q : P × W => iteratedFDeriv ℝ j (a q.1) q.2)
      (univ ×ˢ A))
    {γ : P → W → ℝ → X}
    (hγ : ∀ p w, w ∈ A → γ p w t₀ = a p w ∧
      IsIntegralCurveOn (γ p w) (v p) (Icc t₀ t₁))
    (hstay : ∀ p w, w ∈ A → ∀ t ∈ Icc t₀ t₁, γ p w t ∈ V)
    {t : ℝ} (htime : t ∈ Icc t₀ t₁) :
    ContinuousOn (fun q : P × W => iteratedFDeriv ℝ m (fun w => γ q.1 w t) q.2)
      (univ ×ˢ A) := by
  apply LocalFamilyConvergence.continuousOn_of_tendstoUniformlyOn
    (A := fun p w => iteratedFDeriv ℝ m (fun w => γ p w t) w)
    (isOpen_univ.prod hA)
  · intro p
    have hs : ContDiffOn ℝ ∞ (fun w => γ p w t) A :=
      (contDiffOn_solutionFamily_of_stays hJ hV (hvs p) hA hI
        (has p) (hγ p) (hstay p)).comp
        (contDiff_id.prodMk contDiff_const).contDiffOn (fun w hw => ⟨hw, htime⟩)
    exact (ContinuousOn.continuousOn_iteratedFDeriv hs hA
      (by simp : (m : WithTop ℕ∞) ≤ ∞)).mono (fun _ hx => hx.2)
  · intro p K hK hKA
    have h := tendstoUniformlyOn_iteratedFDeriv_solution m hA hJ hV ht hI
      hvs hvj has haj hγ hstay p hK (fun w hw => (hKA w hw).2)
    exact (h.comp (fun w => (w, t))).mono (fun w hw => ⟨hw, htime⟩)

end ParametricODE
