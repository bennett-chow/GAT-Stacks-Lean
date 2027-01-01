import IndexTheory.Geometry.CollarKernelTimeDerivativeContinuity
import IndexTheory.Geometry.WhitneyChiralContinuity
import IndexTheory.Geometry.CollarWeightedContinuity

/-! # Joint continuity of the weighted collar residual and squared Dirac kernels -/
noncomputable section
open Set Filter Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace IndexTheory.Collar
open SpectralEta

private theorem collar_positive_time_continuity {X F : Type*} [TopologicalSpace X]
    [TopologicalSpace F] {f : ℝ × X → F} {S : Set X}
    (hf : ∀ t₀, 0 < t₀ → t₀ ≤ 1 → ContinuousOn f (Icc t₀ 1 ×ˢ S)) :
    ContinuousOn f (Ioo 0 1 ×ˢ S) := by
  intro z hz
  have ht : z.1 / 2 ≤ 1 := by linarith [hz.1.1,hz.1.2]
  have hc := hf (z.1 / 2) (half_pos hz.1.1) ht z
    ⟨⟨by linarith [hz.1.1], hz.1.2.le⟩, hz.2⟩
  apply hc.mono_of_mem_nhdsWithin
  have hO : {w : ℝ × X | z.1 / 2 < w.1} ∈ 𝓝 z :=
    (isOpen_lt continuous_const continuous_fst).mem_nhds
      (show z.1 / 2 < z.1 by linarith [hz.1.1])
  filter_upwards [nhdsWithin_le_nhds hO, self_mem_nhdsWithin] with w hw hws
  exact ⟨⟨hw.le, hws.1.2.le⟩, hws.2⟩

private theorem collar_cutoff_deriv_zero_off {ψ : ℝ → ℝ} {R ε : ℝ}
    (hψ0 : ∀ u, R / 2 < u → ψ u = 0) (hψε : ∀ u, u < -ε → ψ u = 0) :
    ∀ j : ℕ, ∀ u ∈ {u : ℝ | R / 2 < u ∨ u < -ε}, deriv^[j] ψ u = 0 := by
  have hO : IsOpen {u : ℝ | R / 2 < u ∨ u < -ε} :=
    (isOpen_lt continuous_const continuous_id).union (isOpen_lt continuous_id continuous_const)
  intro j
  induction j with
  | zero => exact fun u hu => hu.elim (hψ0 u) (hψε u)
  | succ j ih =>
    intro u hu
    rw [Function.iterate_succ_apply']
    exact deriv_eq_zero_of_eqOn_zero hO ih hu

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y) (WM : Whitney.Data Euclidean4 M)
  {h : SmoothRiemannianMetric (𝓡 3) Y} {oY : ManifoldOrientation (𝓡 3) Y 3}
  {g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M} {o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4}
  {c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean4) (Y × ℝ) M ∞}

private theorem continuousOn_weighted_cylKernel4_operators {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Du WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) ∧
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Dt WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2)) - ((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Du WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) := by
  have hcψ₁ : ContDiff ℝ ∞ (deriv ψ) := hψ.iterate_deriv 1
  have hcψ₂ : ContDiff ℝ ∞ (deriv (deriv ψ)) := hψ.iterate_deriv 2
  have hψ₁0 : ∀ u, R / 2 < u → deriv ψ u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 1 u (Or.inl hu)
  have hψ₁ε : ∀ u, u < -ε → deriv ψ u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 1 u (Or.inr hu)
  have hψ₂0 : ∀ u, R / 2 < u → deriv (deriv ψ) u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 2 u (Or.inl hu)
  have hψ₂ε : ∀ u, u < -ε → deriv (deriv ψ) u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 2 u (Or.inr hu)
  have hψd0 : ∀ u, R / 2 < u → 2 * deriv ψ u = 0 := by
    intro u hu; rw [hψ₁0 u hu,mul_zero]
  have hψdε : ∀ u, u < -ε → 2 * deriv ψ u = 0 := by
    intro u hu; rw [hψ₁ε u hu,mul_zero]
  have hpr : Continuous (fun w : ℝ × M × M => A4Geom.projPlusW WM g o w.2.2) :=
    (A4Geom.continuous_projPlusW WM g o).comp (continuous_snd.comp continuous_snd)
  have hh : ∀ t₀, 0 < t₀ → t₀ ≤ 1 →
      ContinuousOn (fun w : ℝ × M × M => -((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Du WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2))) (Icc t₀ 1 ×ˢ (K ×ˢ K)) ∧
      ContinuousOn (fun w : ℝ × M × M => -((neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Dt WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2)) - ((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Du WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2))) (Icc t₀ 1 ×ˢ (K ×ˢ K)) := by
    intro t₀ ht₀ ht₀1
    have hk := continuousOn_cylKernel4_time WY WM h oY c c.symm
      c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
      (fun z hz => c.toPartialEquiv.map_target hz) ht₀ ht₀1
    have hkt := continuousOn_cylKernel4Dt_collar WY WM h oY c ht₀
    have hw₀ := continuousOn_weighted_collarKernel c hε hwS hKs hcψ₂.continuous
      hψ₂0 hψ₂ε hϕ hϕ0 hϕε hk.1
    have hw₁ := continuousOn_weighted_collarKernel c hε hwS hKs
      (continuous_const.mul hcψ₁.continuous) hψd0 hψdε hϕ hϕ0 hϕε hk.2
    have hwt := continuousOn_weighted_collarKernel c hε hwS hKs hψ.continuous
      hψ0 hψε hϕ hϕ0 hϕε hkt
    have hp₀ := hw₀.clm_comp hpr.continuousOn
    have hp₁ := hw₁.clm_comp hpr.continuousOn
    have hpt := hwt.clm_comp hpr.continuousOn
    exact ⟨(hp₀.add hp₁).neg, hpt.neg.sub (hp₀.add hp₁)⟩
  exact ⟨collar_positive_time_continuity fun t ht ht1 => (hh t ht ht1).1,
    collar_positive_time_continuity fun t ht ht1 => (hh t ht ht1).2⟩

/-- Joint continuity of the actual weighted positive collar residual,
including the source chirality projection and points outside the collar. -/
theorem continuousOn_weighted_cylResidual_proj {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Du WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) :=
  (continuousOn_weighted_cylKernel4_operators WY WM hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε).1

/-- Joint continuity of the actual weighted positive squared Dirac collar kernel,
including the source chirality projection and points outside the collar. -/
theorem continuousOn_weighted_cylLaplacian_proj {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Dt WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2)) - ((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4 WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Du WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projPlusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) :=
  (continuousOn_weighted_cylKernel4_operators WY WM hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε).2

private theorem continuousOn_weighted_cylKernel4Minus_operators {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDu WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) ∧
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDt WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2)) - ((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDu WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) := by
  have hcψ₁ : ContDiff ℝ ∞ (deriv ψ) := hψ.iterate_deriv 1
  have hcψ₂ : ContDiff ℝ ∞ (deriv (deriv ψ)) := hψ.iterate_deriv 2
  have hψ₁0 : ∀ u, R / 2 < u → deriv ψ u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 1 u (Or.inl hu)
  have hψ₁ε : ∀ u, u < -ε → deriv ψ u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 1 u (Or.inr hu)
  have hψ₂0 : ∀ u, R / 2 < u → deriv (deriv ψ) u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 2 u (Or.inl hu)
  have hψ₂ε : ∀ u, u < -ε → deriv (deriv ψ) u = 0 := fun u hu =>
    collar_cutoff_deriv_zero_off hψ0 hψε 2 u (Or.inr hu)
  have hψd0 : ∀ u, R / 2 < u → 2 * deriv ψ u = 0 := by
    intro u hu; rw [hψ₁0 u hu,mul_zero]
  have hψdε : ∀ u, u < -ε → 2 * deriv ψ u = 0 := by
    intro u hu; rw [hψ₁ε u hu,mul_zero]
  have hpr : Continuous (fun w : ℝ × M × M => A4Geom.projMinusW WM g o w.2.2) :=
    (A4Geom.continuous_projMinusW WM g o).comp (continuous_snd.comp continuous_snd)
  have hh : ∀ t₀, 0 < t₀ → t₀ ≤ 1 →
      ContinuousOn (fun w : ℝ × M × M => -((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDu WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2))) (Icc t₀ 1 ×ˢ (K ×ˢ K)) ∧
      ContinuousOn (fun w : ℝ × M × M => -((neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDt WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2)) - ((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDu WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2))) (Icc t₀ 1 ×ˢ (K ×ˢ K)) := by
    intro t₀ ht₀ ht₀1
    have hk := continuousOn_cylKernel4Minus_time WY WM h oY c c.symm
      c.open_source c.contMDiffOn c.open_target c.symm.contMDiffOn
      (fun z hz => c.toPartialEquiv.map_target hz) ht₀ ht₀1
    have hkt := continuousOn_cylKernel4MinusDt_collar WY WM h oY c ht₀
    have hw₀ := continuousOn_weighted_collarKernel c hε hwS hKs hcψ₂.continuous
      hψ₂0 hψ₂ε hϕ hϕ0 hϕε hk.1
    have hw₁ := continuousOn_weighted_collarKernel c hε hwS hKs
      (continuous_const.mul hcψ₁.continuous) hψd0 hψdε hϕ hϕ0 hϕε hk.2
    have hwt := continuousOn_weighted_collarKernel c hε hwS hKs hψ.continuous
      hψ0 hψε hϕ hϕ0 hϕε hkt
    have hp₀ := hw₀.clm_comp hpr.continuousOn
    have hp₁ := hw₁.clm_comp hpr.continuousOn
    have hpt := hwt.clm_comp hpr.continuousOn
    exact ⟨(hp₀.add hp₁).neg, hpt.neg.sub (hp₀.add hp₁)⟩
  exact ⟨collar_positive_time_continuity fun t ht ht1 => (hh t ht ht1).1,
    collar_positive_time_continuity fun t ht ht1 => (hh t ht ht1).2⟩

/-- Joint continuity of the actual weighted negative collar residual,
including the source chirality projection and points outside the collar. -/
theorem continuousOn_weighted_cylResidualMinus_proj {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDu WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) :=
  (continuousOn_weighted_cylKernel4Minus_operators WY WM hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε).1

/-- Joint continuity of the actual weighted negative squared Dirac collar kernel,
including the source chirality projection and points outside the collar. -/
theorem continuousOn_weighted_cylLaplacianMinus_proj {R ε : ℝ} (hε : 0 < ε)
    (hwS : (univ : Set Y) ×ˢ Icc (-R / 2) ε ⊆ c.source) {K : Set M}
    (hKs : ∀ p ∈ c.source, c p ∈ K → -R / 2 ≤ p.2 → p.2 ≤ ε → p.2 ≤ 0)
    {ψ ϕ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ∀ u, R / 2 < u → ψ u = 0)
    (hψε : ∀ u, u < -ε → ψ u = 0) (hϕ : Continuous ϕ)
    (hϕ0 : ∀ u, R / 2 < u → ϕ u = 0) (hϕε : ∀ u, u < -ε → ϕ u = 0) :
    ContinuousOn (fun w : ℝ × M × M => -((neckWeight c ψ w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDt WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2)) - ((neckWeight c (deriv (deriv ψ)) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4Minus WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2) +
      (neckWeight c (fun u => 2 * deriv ψ u) w.2.1 * neckWeight c ϕ w.2.2) •
        (cylKernel4MinusDu WY WM h oY c c.symm w.1 w.2.1 w.2.2).comp (A4Geom.projMinusW WM g o w.2.2))) (Ioo 0 1 ×ˢ (K ×ˢ K)) :=
  (continuousOn_weighted_cylKernel4Minus_operators WY WM hε hwS hKs hψ hψ0 hψε hϕ hϕ0 hϕε).2

end IndexTheory.Collar
