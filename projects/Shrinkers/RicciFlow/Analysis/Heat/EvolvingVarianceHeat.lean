/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.EvolvingHeatPDEConjugate

/-!
# The two-point heat evolution of the evolving heat kernel

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36(B)
(`H_n`-concentration), evolving case. The variance of two conjugate heat-kernel measures is
`Var(ν_{x,t;s}, ν_{y,t;s}) = ∫∫ K(x,t;a,s) K(y,t;b,s) d_s(a,b)² dg_s(a) dg_s(b)`, the heat
evolution on `M × M` of the squared distance at time `s`. This file proves the properties of
such two-point evolutions used in the maximum principle of [7, Theorem 3.5], for any continuous
initial function `Φ` on `M × M`:
`productEvolution g K s Φ t x y = ∫_{M×M} Φ(a, b) K(x,t;a,s) K(y,t;b,s) d(g_s ⊗ g_s)`.

Let `K` satisfy the evolving heat-kernel contract `IsEvolvingHeatKernel g a b K` (its existence
is not proved here).

- `continuousOn_productEvolution`: joint continuity on `[c, b] × M × M` for `s < c`;
- `contMDiff_productEvolution_left`, `contMDiff_productEvolution_right`: smoothness in each
  point;
- `hasDerivAt_productEvolution`: the heat equation on `M × M`,
  `∂_t V = Δ_x V + Δ_y V`, at times `s < t < b` (differentiation under the integral, the
  contract's forward equation, and the Laplacian through the integral);
- `eventually_abs_productEvolution_sub_lt`: the uniform initial limit `V(t) → Φ` as `t ↓ s`
  (from the contract's one-variable uniform limit and compactness).
-/

open MeasureTheory ProbabilityTheory Set Filter Function Bundle
open RicciFlow.Analysis.Heat.Evolving
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Analysis.Heat.SmoothKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M]

attribute [local instance] borelOf

variable {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}

/-- **The two-point heat evolution.** For data `Φ` on `M × M` at time `s`, its evolution at time
`t` under the product kernel:
`∫_{M×M} Φ(p) K(x, t; p₁, s) K(y, t; p₂, s) d(g_s ⊗ g_s)(p)`. -/
def productEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (s : ℝ)
    (Φ : M × M → ℝ) (t : ℝ) (x y : M) : ℝ :=
  ∫ p : M × M, Φ p * (K x t p.1 s * K y t p.2 s) ∂((sliceVolume g s).prod (sliceVolume g s))

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- For `a ≤ s < r ≤ b`, the product kernel is jointly smooth in `(x, (p₁, p₂))`. -/
theorem contMDiff_productKernel_left (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b) (y : M) :
    ContMDiff (I.prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : M × (M × M) => K q.1 r q.2.1 s * K y r q.2.2 s) := by
  have h := contMDiff_kernel_earlier_later hK.smooth has hsr hrb
  have h1 : ContMDiff (I.prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q : M × (M × M) => K q.1 r q.2.1 s) :=
    h.comp (contMDiff_snd.fst.prodMk contMDiff_fst)
  have h2 : ContMDiff (I.prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q : M × (M × M) => K y r q.2.2 s) :=
    h.comp (contMDiff_snd.snd.prodMk contMDiff_const)
  exact h1.mul h2

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- For `a ≤ s < r ≤ b`, the product kernel is jointly smooth in `(y, (p₁, p₂))`. -/
theorem contMDiff_productKernel_right (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b) (x : M) :
    ContMDiff (I.prod (I.prod I)) 𝓘(ℝ, ℝ) ∞
      (fun q : M × (M × M) => K x r q.2.1 s * K q.1 r q.2.2 s) := by
  have h := contMDiff_kernel_earlier_later hK.smooth has hsr hrb
  have h1 : ContMDiff (I.prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q : M × (M × M) => K x r q.2.1 s) :=
    h.comp (contMDiff_snd.fst.prodMk contMDiff_const)
  have h2 : ContMDiff (I.prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ (fun q : M × (M × M) => K q.1 r q.2.2 s) :=
    h.comp (contMDiff_snd.snd.prodMk contMDiff_fst)
  exact h1.mul h2

omit [NeZero (Module.finrank ℝ E)] in
/-- **Smoothness in the first point.** -/
theorem contMDiff_productEvolution_left (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b) {Φ : M × M → ℝ} (hΦ : Continuous Φ) (y : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => productEvolution g K s Φ r x y) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := ContMDiff.integral_smul_continuous ((sliceVolume g s).prod (sliceVolume g s))
    (fun q : M × (M × M) => K q.1 r q.2.1 s * K y r q.2.2 s)
    (contMDiff_productKernel_left hK has hsr hrb y) Φ hΦ
  simp only [smul_eq_mul] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
/-- **Smoothness in the second point.** -/
theorem contMDiff_productEvolution_right (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b) {Φ : M × M → ℝ} (hΦ : Continuous Φ) (x : M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y => productEvolution g K s Φ r x y) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h := ContMDiff.integral_smul_continuous ((sliceVolume g s).prod (sliceVolume g s))
    (fun q : M × (M × M) => K x r q.2.1 s * K q.1 r q.2.2 s)
    (contMDiff_productKernel_right hK has hsr hrb x) Φ hΦ
  simp only [smul_eq_mul] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Joint continuity away from the initial time.** For `s < c`, the two-point evolution is
jointly continuous on `[c, b] × M × M`. -/
theorem continuousOn_productEvolution (hK : IsEvolvingHeatKernel g a b K) {s c : ℝ}
    (has : a ≤ s) (hsc : s < c) {Φ : M × M → ℝ} (hΦ : Continuous Φ) :
    ContinuousOn (fun q : ℝ × M × M => productEvolution g K s Φ q.1 q.2.1 q.2.2)
      (Icc c b ×ˢ univ) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hkc := continuousOn_kernel_later hK.smooth has
  set S : Set (ℝ × M × M) := Icc c b ×ˢ univ with hS
  have hF : ContinuousOn (fun z : (ℝ × M × M) × (M × M) =>
      Φ z.2 * (K z.1.2.1 z.1.1 z.2.1 s * K z.1.2.2 z.1.1 z.2.2 s)) (S ×ˢ univ) := by
    have c1 : Continuous (fun z : (ℝ × M × M) × (M × M) => (z.1.1, z.1.2.1, z.2.1)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd.fst)
    have c2 : Continuous (fun z : (ℝ × M × M) × (M × M) => (z.1.1, z.1.2.2, z.2.2)) :=
      continuous_fst.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd.snd)
    have h1 : ContinuousOn (fun z : (ℝ × M × M) × (M × M) => K z.1.2.1 z.1.1 z.2.1 s)
        (S ×ˢ univ) := hkc.comp c1.continuousOn
          fun z hz => ⟨⟨hsc.trans_le hz.1.1.1, hz.1.1.2⟩, mem_univ _⟩
    have h2 : ContinuousOn (fun z : (ℝ × M × M) × (M × M) => K z.1.2.2 z.1.1 z.2.2 s)
        (S ×ˢ univ) := hkc.comp c2.continuousOn
          fun z hz => ⟨⟨hsc.trans_le hz.1.1.1, hz.1.1.2⟩, mem_univ _⟩
    exact (hΦ.comp continuous_snd).continuousOn.mul (h1.mul h2)
  have hSc : IsCompact S := isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := (hSc.prod isCompact_univ).exists_bound_of_continuousOn hF
  refine continuousOn_of_dominated (bound := fun _ => C) (fun q hq => ?_)
    (fun q hq => ae_of_all _ fun p => hC (q, p) ⟨hq, mem_univ p⟩) (integrable_const C)
    (ae_of_all _ fun p => ?_)
  · exact (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun p _ => ⟨hq, mem_univ p⟩).aestronglyMeasurable_of_isCompact isCompact_univ
      MeasurableSet.univ |>.mono_measure (by rw [Measure.restrict_univ])
  · exact hF.comp (continuous_id.prodMk continuous_const).continuousOn fun q hq => ⟨hq, mem_univ _⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
/-- The Laplacian of a smooth function times a constant. -/
theorem sliceLaplacian_mul_const (g : ℝ → SmoothRiemannianMetric I M) (r : ℝ) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) 2 f) (c : ℝ) (x : M) :
    sliceLaplacian g r (fun z => f z * c) x = sliceLaplacian g r f x * c := by
  have h := scalarGenerator_const_mul (g r) 0 c isOpen_univ hf.contMDiffOn (mem_univ x)
  simp only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero] at h
  have e : (fun z => f z * c) = fun z => c * f z := funext fun z => mul_comm _ _
  rw [sliceLaplacian, e, h, mul_comm]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- **The Laplacian in the first point passes through the two-point evolution.** -/
theorem sliceLaplacian_productEvolution_left (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b) {Φ : M × M → ℝ} (hΦ : Continuous Φ) (x y : M) :
    Integrable (fun p : M × M => Φ p * (sliceLaplacian g r (fun z => K z r p.1 s) x *
        K y r p.2 s)) ((sliceVolume g s).prod (sliceVolume g s)) ∧
      sliceLaplacian g r (fun z => productEvolution g K s Φ r z y) x =
        ∫ p : M × M, Φ p * (sliceLaplacian g r (fun z => K z r p.1 s) x * K y r p.2 s)
          ∂((sliceVolume g s).prod (sliceVolume g s)) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hk := contMDiff_productKernel_left hK has hsr hrb y
  obtain ⟨hi, he⟩ := scalarGenerator_integral_mul (g r) 0
    ((sliceVolume g s).prod (sliceVolume g s)) isOpen_univ
    (fun q : M × (M × M) => K q.1 r q.2.1 s * K y r q.2.2 s)
    (by rw [univ_prod_univ]; exact hk.contMDiffOn) Φ hΦ (mem_univ x)
  have hks (p : M × M) : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun z => K z r p.1 s) :=
    ((contMDiff_kernel_earlier_later hK.smooth has hsr hrb).comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  have hpt (p : M × M) : scalarGenerator (g r) 0 (fun z => K z r p.1 s * K y r p.2 s) x =
      sliceLaplacian g r (fun z => K z r p.1 s) x * K y r p.2 s := by
    rw [← sliceLaplacian_mul_const g r (hks p)]
    simp only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero]
    rfl
  simp only [hpt] at hi he
  refine ⟨hi, ?_⟩
  rw [← he]
  simp only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- **The Laplacian in the second point passes through the two-point evolution.** -/
theorem sliceLaplacian_productEvolution_right (hK : IsEvolvingHeatKernel g a b K) {s r : ℝ}
    (has : a ≤ s) (hsr : s < r) (hrb : r ≤ b) {Φ : M × M → ℝ} (hΦ : Continuous Φ) (x y : M) :
    Integrable (fun p : M × M => Φ p * (K x r p.1 s *
        sliceLaplacian g r (fun z => K z r p.2 s) y)) ((sliceVolume g s).prod (sliceVolume g s)) ∧
      sliceLaplacian g r (fun z => productEvolution g K s Φ r x z) y =
        ∫ p : M × M, Φ p * (K x r p.1 s * sliceLaplacian g r (fun z => K z r p.2 s) y)
          ∂((sliceVolume g s).prod (sliceVolume g s)) := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hk := contMDiff_productKernel_right hK has hsr hrb x
  obtain ⟨hi, he⟩ := scalarGenerator_integral_mul (g r) 0
    ((sliceVolume g s).prod (sliceVolume g s)) isOpen_univ
    (fun q : M × (M × M) => K x r q.2.1 s * K q.1 r q.2.2 s)
    (by rw [univ_prod_univ]; exact hk.contMDiffOn) Φ hΦ (mem_univ y)
  have hks (p : M × M) : ContMDiff I 𝓘(ℝ, ℝ) 2 (fun z => K z r p.2 s) :=
    ((contMDiff_kernel_earlier_later hK.smooth has hsr hrb).comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by simp)
  have hpt (p : M × M) : scalarGenerator (g r) 0 (fun z => K x r p.1 s * K z r p.2 s) y =
      K x r p.1 s * sliceLaplacian g r (fun z => K z r p.2 s) y := by
    have h := scalarGenerator_const_mul (g r) 0 (K x r p.1 s) isOpen_univ (hks p).contMDiffOn
      (mem_univ y)
    rw [h]
    simp only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero]
    rfl
  simp only [hpt] at hi he
  refine ⟨hi, ?_⟩
  rw [← he]
  simp only [scalarGenerator, Pi.zero_apply, zero_mul, sub_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
/-- **The heat equation on `M × M`.** At times `s < t < b`, the two-point evolution satisfies
`∂_t V(t, x, y) = Δ_x V(t, x, y) + Δ_y V(t, x, y)`, with the Laplacians of `g_t`. -/
theorem hasDerivAt_productEvolution (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ}
    (has : a ≤ s) (ht : t ∈ Ioo s b) {Φ : M × M → ℝ} (hΦ : Continuous Φ) (x y : M) :
    HasDerivAt (fun r => productEvolution g K s Φ r x y)
      (sliceLaplacian g t (fun z => productEvolution g K s Φ t z y) x +
        sliceLaplacian g t (fun z => productEvolution g K s Φ t x z) y) t := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  set μ : Measure (M × M) := (sliceVolume g s).prod (sliceVolume g s) with hμ
  set U : Set ℝ := Ioo s b with hU
  have hUo : IsOpen U := isOpen_Ioo
  set k : ℝ × (M × M) → ℝ := fun q => K x q.1 q.2.1 s * K y q.1 q.2.2 s with hkdef
  have hk : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ) ∞ k (U ×ˢ univ) := by
    have h1 := contMDiffOn_kernelUncurry_comp (IP := 𝓘(ℝ, ℝ).prod (I.prod I)) hK.smooth
      (ι := fun q : ℝ × (M × M) => ((q.1, x), (s, q.2.1)))
      ((contMDiff_fst.prodMk contMDiff_const).prodMk (contMDiff_const.prodMk contMDiff_snd.fst))
      (hUo.prod isOpen_univ) fun q hq => ⟨has, hq.1.1, hq.1.2.le⟩
    have h2 := contMDiffOn_kernelUncurry_comp (IP := 𝓘(ℝ, ℝ).prod (I.prod I)) hK.smooth
      (ι := fun q : ℝ × (M × M) => ((q.1, y), (s, q.2.2)))
      ((contMDiff_fst.prodMk contMDiff_const).prodMk (contMDiff_const.prodMk contMDiff_snd.snd))
      (hUo.prod isOpen_univ) fun q hq => ⟨has, hq.1.1, hq.1.2.le⟩
    exact h1.mul h2
  have hkd : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod I)) 𝓘(ℝ, ℝ →L[ℝ] ℝ) ∞
      (fun q : ℝ × (M × M) => fderiv ℝ (fun r => k (r, q.2)) q.1) (U ×ˢ univ) := by
    intro q hq
    exact ((hk.contMDiffAt ((hUo.prod isOpen_univ).mem_nhds hq)).fderiv_fst
      (m := ∞) (by simp)).contMDiffWithinAt
  have hks (u : ℝ) (hu : u ∈ U) (p : M × M) : DifferentiableAt ℝ (fun r => k (r, p)) u := by
    have hs := (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ hv => ⟨hv, mem_univ p⟩)).contDiffOn.contDiffAt (hUo.mem_nhds hu)
    exact hs.differentiableAt (by simp)
  have htime := hasFDerivAt_integral_compactOn μ hUo (fun r p => Φ p * k (r, p))
    (fun r p => Φ p • fderiv ℝ (fun r' => k (r', p)) r)
    ((hΦ.comp continuous_snd).continuousOn.mul hk.continuousOn)
    ((hΦ.comp continuous_snd).continuousOn.smul hkd.continuousOn)
    (fun u hu p => ((hks u hu p).hasFDerivAt).const_mul (Φ p)) t ht
  have hcD : Continuous (fun p : M × M => Φ p • fderiv ℝ (fun r' => k (r', p)) t) :=
    hΦ.smul (hkd.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun p => ⟨ht, mem_univ p⟩))
  have hiD : Integrable (fun p : M × M => Φ p • fderiv ℝ (fun r' => k (r', p)) t) μ :=
    integrableOn_univ.mp (hcD.continuousOn.integrableOn_compact isCompact_univ)
  have hd : HasDerivAt (fun r => productEvolution g K s Φ r x y)
      (∫ p, Φ p * deriv (fun r => k (r, p)) t ∂μ) t := by
    have h := htime.hasDerivAt
    rw [ContinuousLinearMap.integral_apply hiD] at h
    simp only [smul_apply, smul_eq_mul, fderiv_apply_one_eq_deriv] at h
    exact h
  -- the kernel derivative from the forward equation
  have hfw (z : M) (q : M) : HasDerivAt (fun r => K z r q s)
      (sliceLaplacian g t (fun w => K w t q s) z) t :=
    (hK.forward s t has ht.1 ht.2.le z q).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hderiv (p : M × M) : deriv (fun r => k (r, p)) t =
      sliceLaplacian g t (fun z => K z t p.1 s) x * K y t p.2 s +
        K x t p.1 s * sliceLaplacian g t (fun z => K z t p.2 s) y :=
    ((hfw x p.1).mul (hfw y p.2)).deriv
  obtain ⟨hiL, hL⟩ := sliceLaplacian_productEvolution_left hK has ht.1 ht.2.le hΦ x y
  obtain ⟨hiR, hR⟩ := sliceLaplacian_productEvolution_right hK has ht.1 ht.2.le hΦ x y
  refine hd.congr_deriv ?_
  rw [hL, hR, ← integral_add hiL hiR]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [hderiv]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- A conjugate heat-kernel average of a function bounded by `c` is bounded by `c`. -/
theorem abs_integral_kernel_mul_le (hK : IsEvolvingHeatKernel g a b K) {s t : ℝ} (has : a ≤ s)
    (hst : s < t) (htb : t ≤ b) (x : M) {h : M → ℝ} {c : ℝ} (hc : ∀ w, |h w| ≤ c) :
    |∫ w, K x t w s * h w ∂sliceVolume g s| ≤ c := by
  have := borelSpace_borelOf M
  have hKc : Continuous fun w => K x t w s :=
    (continuous_of_kernelSmoothOn hK.smooth has hst htb).comp
      (continuous_const.prodMk continuous_id)
  have hpos (w : M) : 0 ≤ K x t w s := (hK.positive s t has hst htb x w).le
  have hb : ∫ w, K x t w s * c ∂sliceVolume g s = c := by
    rw [integral_mul_const, hK.mass s t has hst htb x, one_mul]
  rw [← Real.norm_eq_abs, ← hb]
  refine norm_integral_le_of_norm_le
    ((hKc.mul continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _))
    (ae_of_all _ fun w => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos w)]
  exact mul_le_mul_of_nonneg_left (hc w) (hpos w)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Uniform initial limit with a parameter.** For continuous `Ψ` on `M × M` and `s ∈ [a, b)`,
`∫ K(x, t; w, s) Ψ(w, z) dg_s(w) → Ψ(x, z)` as `t ↓ s`, uniformly in `(x, z)`. -/
theorem eventually_abs_integral_kernel_param_sub_lt (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {Ψ : M × M → ℝ} (hΨ : Continuous Ψ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[Ioc s b] s, ∀ x z : M,
      |∫ w, K x t w s * Ψ (w, z) ∂sliceVolume g s - Ψ (x, z)| < η := by
  have := borelSpace_borelOf M
  set η₃ : ℝ := η / 3 with hη₃
  have hη₃pos : 0 < η₃ := by positivity
  -- equicontinuity in the parameter
  set U : M → Set M := fun z₀ => {z | ∀ w, |Ψ (w, z) - Ψ (w, z₀)| < η₃} with hUdef
  have hU : ∀ z₀, U z₀ ∈ 𝓝 z₀ := by
    intro z₀
    have h := (isCompact_univ (X := M)).eventually_forall_of_forall_eventually
      (x₀ := z₀) (P := fun z w => |Ψ (w, z) - Ψ (w, z₀)| < η₃) (fun w₀ _ => by
        have hc : Continuous fun q : M × M => Ψ (q.2, q.1) - Ψ (q.2, z₀) :=
          (hΨ.comp (continuous_snd.prodMk continuous_fst)).sub
            (hΨ.comp (continuous_snd.prodMk continuous_const))
        have h0 : (fun q : M × M => Ψ (q.2, q.1) - Ψ (q.2, z₀)) (z₀, w₀) = 0 := sub_self _
        have hm : Ioo (-η₃) η₃ ∈ 𝓝 ((fun q : M × M => Ψ (q.2, q.1) - Ψ (q.2, z₀)) (z₀, w₀)) := by
          rw [h0]
          exact Ioo_mem_nhds (by linarith) hη₃pos
        filter_upwards [hc.continuousAt.preimage_mem_nhds hm] with q hq
        exact abs_lt.mpr hq)
    filter_upwards [h] with z hz w using hz w (mem_univ w)
  obtain ⟨T, hT⟩ := (isCompact_univ (X := M)).elim_nhds_subcover U fun z₀ _ => hU z₀
  -- the one-variable uniform limits at the finitely many parameters
  have hfin : ∀ᶠ t in 𝓝[Ioc s b] s, ∀ z₀ ∈ T, ∀ x,
      |kernelEvolution g K s (fun w => Ψ (w, z₀)) t x - Ψ (x, z₀)| < η₃ := by
    rw [Filter.eventually_all_finset]
    intro z₀ _
    have hu := hK.uniformInitial s hs (fun w => Ψ (w, z₀))
      (hΨ.comp (continuous_id.prodMk continuous_const))
    rw [Metric.tendstoUniformly_iff] at hu
    filter_upwards [hu η₃ hη₃pos] with t ht x
    rw [← Real.dist_eq, dist_comm]
    exact ht x
  filter_upwards [hfin, self_mem_nhdsWithin] with t ht hts x z
  obtain ⟨z₀, hz₀T, hz₀⟩ : ∃ z₀ ∈ T, z ∈ U z₀ := by
    have := hT.2 (mem_univ z)
    simpa only [mem_iUnion, exists_prop] using this
  have hst : s < t := hts.1
  have hev : kernelEvolution g K s (fun w => Ψ (w, z₀)) t x =
      ∫ w, K x t w s * Ψ (w, z₀) ∂sliceVolume g s := by
    simp only [kernelEvolution, hst.ne', ↓reduceIte]
  have h2 := ht z₀ hz₀T x
  rw [hev] at h2
  have hKc : Continuous fun w => K x t w s :=
    (continuous_of_kernelSmoothOn hK.smooth hs.1 hst hts.2).comp
      (continuous_const.prodMk continuous_id)
  have hi (z' : M) : Integrable (fun w => K x t w s * Ψ (w, z')) (sliceVolume g s) :=
    (hKc.mul (hΨ.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have h1 : |∫ w, K x t w s * (Ψ (w, z) - Ψ (w, z₀)) ∂sliceVolume g s| ≤ η₃ :=
    abs_integral_kernel_mul_le hK hs.1 hst hts.2 x fun w => (hz₀ w).le
  have hi' : Integrable (fun w => K x t w s * (Ψ (w, z) - Ψ (w, z₀))) (sliceVolume g s) :=
    (hKc.mul ((hΨ.comp (continuous_id.prodMk continuous_const)).sub
      (hΨ.comp (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hsplit : ∫ w, K x t w s * Ψ (w, z) ∂sliceVolume g s =
      ∫ w, K x t w s * (Ψ (w, z) - Ψ (w, z₀)) ∂sliceVolume g s +
        ∫ w, K x t w s * Ψ (w, z₀) ∂sliceVolume g s := by
    rw [← integral_add hi' (hi z₀)]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring
  have h3 : |Ψ (x, z₀) - Ψ (x, z)| < η₃ := by
    rw [abs_sub_comm]
    exact hz₀ x
  rw [hsplit]
  calc |∫ w, K x t w s * (Ψ (w, z) - Ψ (w, z₀)) ∂sliceVolume g s +
        ∫ w, K x t w s * Ψ (w, z₀) ∂sliceVolume g s - Ψ (x, z)|
      = |∫ w, K x t w s * (Ψ (w, z) - Ψ (w, z₀)) ∂sliceVolume g s +
          (∫ w, K x t w s * Ψ (w, z₀) ∂sliceVolume g s - Ψ (x, z₀)) +
          (Ψ (x, z₀) - Ψ (x, z))| := by ring_nf
    _ ≤ |∫ w, K x t w s * (Ψ (w, z) - Ψ (w, z₀)) ∂sliceVolume g s| +
          |∫ w, K x t w s * Ψ (w, z₀) ∂sliceVolume g s - Ψ (x, z₀)| +
          |Ψ (x, z₀) - Ψ (x, z)| := abs_add_three _ _ _
    _ < η₃ + η₃ + η₃ := by linarith
    _ = η := by rw [hη₃]; ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- **Uniform initial limit of the two-point evolution.** For continuous `Φ` and `s ∈ [a, b)`,
`V(t, x, y) → Φ(x, y)` as `t ↓ s`, uniformly in `(x, y)`. -/
theorem eventually_abs_productEvolution_sub_lt (hK : IsEvolvingHeatKernel g a b K) {s : ℝ}
    (hs : s ∈ Ico a b) {Φ : M × M → ℝ} (hΦ : Continuous Φ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[Ioc s b] s, ∀ x y : M, |productEvolution g K s Φ t x y - Φ (x, y)| < η := by
  have := borelSpace_borelOf M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have h1 := eventually_abs_integral_kernel_param_sub_lt hK hs hΦ (half_pos hη)
  have h2 := eventually_abs_integral_kernel_param_sub_lt hK hs
    (hΦ.comp (continuous_snd.prodMk continuous_fst)) (half_pos hη)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 hts x y
  have hst : s < t := hts.1
  have hKc (z : M) : Continuous fun w => K z t w s :=
    (continuous_of_kernelSmoothOn hK.smooth hs.1 hst hts.2).comp
      (continuous_const.prodMk continuous_id)
  -- Fubini
  set W : M → ℝ := fun w => ∫ w', K y t w' s * Φ (w, w') ∂sliceVolume g s with hWdef
  have hWc : Continuous W := by
    have hc : Continuous fun q : M × M => K y t q.2 s * Φ (q.1, q.2) :=
      ((continuous_of_kernelSmoothOn hK.smooth hs.1 hst hts.2).comp
        (continuous_const.prodMk continuous_snd)).mul hΦ
    obtain ⟨C, hC⟩ := (isCompact_univ (X := M × M)).exists_bound_of_continuousOn hc.continuousOn
    exact continuous_of_dominated (bound := fun _ => C)
      (fun w => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun w => ae_of_all _ fun w' => hC (w, w') (mem_univ _)) (integrable_const C)
      (ae_of_all _ fun w' => hc.comp (continuous_id.prodMk continuous_const))
  have hfub : productEvolution g K s Φ t x y = ∫ w, K x t w s * W w ∂sliceVolume g s := by
    have hint : Integrable (fun p : M × M => Φ p * (K x t p.1 s * K y t p.2 s))
        ((sliceVolume g s).prod (sliceVolume g s)) := by
      have hc : Continuous (fun p : M × M => Φ p * (K x t p.1 s * K y t p.2 s)) :=
        hΦ.mul (((hKc x).comp continuous_fst).mul ((hKc y).comp continuous_snd))
      exact integrableOn_univ.mp (hc.continuousOn.integrableOn_compact isCompact_univ)
    rw [productEvolution, integral_prod _ hint]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [hWdef]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w' => ?_)
    ring
  have hA : |∫ w, K x t w s * (W w - Φ (w, y)) ∂sliceVolume g s| ≤ η / 2 :=
    abs_integral_kernel_mul_le hK hs.1 hst hts.2 x fun w => (ht2 y w).le
  have hB := ht1 x y
  have hsplit : ∫ w, K x t w s * W w ∂sliceVolume g s =
      ∫ w, K x t w s * (W w - Φ (w, y)) ∂sliceVolume g s +
        ∫ w, K x t w s * Φ (w, y) ∂sliceVolume g s := by
    have hi1 : Integrable (fun w => K x t w s * W w) (sliceVolume g s) :=
      ((hKc x).mul hWc).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (fun w => K x t w s * Φ (w, y)) (sliceVolume g s) :=
      ((hKc x).mul (hΦ.comp (continuous_id.prodMk continuous_const)))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi3 : Integrable (fun w => K x t w s * (W w - Φ (w, y))) (sliceVolume g s) :=
      ((hKc x).mul (hWc.sub (hΦ.comp (continuous_id.prodMk continuous_const))))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_add hi3 hi2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring
  rw [hfub, hsplit]
  calc |∫ w, K x t w s * (W w - Φ (w, y)) ∂sliceVolume g s +
        ∫ w, K x t w s * Φ (w, y) ∂sliceVolume g s - Φ (x, y)|
      = |∫ w, K x t w s * (W w - Φ (w, y)) ∂sliceVolume g s +
          (∫ w, K x t w s * Φ (w, y) ∂sliceVolume g s - Φ (x, y))| := by ring_nf
    _ ≤ |∫ w, K x t w s * (W w - Φ (w, y)) ∂sliceVolume g s| +
          |∫ w, K x t w s * Φ (w, y) ∂sliceVolume g s - Φ (x, y)| := abs_add_le _ _
    _ < η / 2 + η / 2 := by linarith
    _ = η := add_halves η

end RicciFlow.Analysis.Heat.SmoothKernel

end
