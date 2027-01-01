/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ActualParametrixRemainder
import RicciFlow.Analysis.Heat.Evolving.NormalParametrixPointwise
import RicciFlow.Analysis.Heat.Evolving.NormalizedParametrixRemainder
import RicciFlow.Analysis.Heat.Evolving.KernelMetricCongr
import RicciFlow.Analysis.Heat.Evolving.KernelModelTransport
import RicciFlow.Geometry.Metric.Family.Extension
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# A uniform normalized bound for the actual kernel on a compact slab

The same kernel has one finite bound after multiplication by the dimensional
power of its time gap, uniformly in both times and both spatial poles. The
constant may depend on the fixed metric family and its compact time slab.
This supplies a finite starting bound for a later bootstrap; it is not a
dimensional heat-kernel estimate.

The proof bounds the actual parametrix amplitude jointly across equal times,
then uses the actual residual comparison on the whole slab. No second kernel
is selected, and no pointwise kernel estimate is assumed.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold DifferentialGeometry HeatParametrix
open DifferentialGeometry.Geometry.Riemannian
open RicciFlow.Geometry.Metric
open scoped ContDiff Topology Manifold
namespace RicciFlow.Analysis.Heat.Evolving

section InnerProduct
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private theorem atlasKernel_uniform_normalized_bound
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J)
    {a b : ℝ} (hab : a < b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) :
    ∃ C ≥ 0, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * |K x t y s| ≤ C := by
  let n := Module.finrank ℝ E
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hN : (Module.finrank ℝ E : ℝ) / 2 < n := by dsimp only [n]; linarith
  have hden : 0 < (n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2 := by linarith
  have hc := contMDiffOn_normalParametrixAmplitude g d.coefficients d.isOpen_domain
    d.base d.radius n d.smooth_phase (fun j _ => d.smooth_coefficients j) d.cutoff_zero
  have hcompact : IsCompact (Icc a b ×ˢ (Icc a b ×ˢ (univ : Set (M × M)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  have hsubset : Icc a b ×ˢ (Icc a b ×ˢ (univ : Set (M × M))) ⊆
      {z : ℝ × (ℝ × (M × M)) | (z.2.1, z.2.2.1) ∈ d.base} := by
    intro z hz
    exact d.full_base z.2.1 (hKJ hz.2.1) z.2.2.1
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn (hc.continuousOn.mono hsubset)
  have hP := Pseudolocality.atlasParametrix_kernelSmoothOn basis g d n hKJ
  have hδ := Pseudolocality.atlasParametrix_signedApproximateIdentity basis g d n hKJ
  obtain ⟨A, hA, hR⟩ :=
    Pseudolocality.atlasParametrix_residualBound basis g d n hab.le hKJ hg
  have hF := Pseudolocality.finiteRemainderLaw_of_residualBound hg hK hP hδ
    (by linarith : -1 < (n : ℝ) - (Module.finrank ℝ E : ℝ) / 2) (hR (b - a))
  let D := (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    (A / ((n : ℝ) + 1 - (Module.finrank ℝ E : ℝ) / 2))
  have hD : 0 ≤ D := mul_nonneg (Real.rpow_nonneg (by positivity) _) (div_nonneg hA hden.le)
  let C := max 0 B + D * (b - a) ^ (n + 1)
  have hC : 0 ≤ C := add_nonneg (le_max_left _ _) (mul_nonneg hD (pow_nonneg (by linarith) _))
  have hπ : 0 < (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C / (4 * Real.pi) ^ ((Module.finrank ℝ E : ℝ) / 2),
    div_nonneg hC hπ.le, ?_⟩
  intro s t has hst htb x y
  have hgap : 0 < t - s := sub_pos.mpr hst
  have hcap : t - s ≤ b - a := by linarith
  have hta : t ∈ Ioc a b := ⟨has.trans_lt hst, htb⟩
  have hτ : t - s ∈ Ioc (0 : ℝ) (min (b - a) (t - a)) :=
    ⟨hgap, le_min hcap (by linarith)⟩
  have hamp :
      |normalParametrixAmplitude g d.coefficients d.domain d.radius n s (t, y, x)| ≤
        max 0 B := by
    have hh := hB (s, t, y, x)
      ⟨⟨has, hst.le.trans htb⟩, ⟨has.trans hst.le, htb⟩, mem_univ _⟩
    simpa only [Real.norm_eq_abs] using hh.trans (le_max_right 0 B)
  have he :
      Real.exp (-((riemannianEDistOf (g t) y x).toReal ^ 2) / (4 * (t - s))) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hproto :
      |Pseudolocality.normalizedTerminalDensity n
        (Pseudolocality.atlasParametrix basis g J₀ J d n) x t (t - s) y| ≤ max 0 B := by
    change |(4 * Real.pi * (t - s)) ^ ((n : ℝ) / 2) *
      normalParametrix g d.coefficients d.domain d.radius n (t - (t - s)) (t, y, x)| ≤ _
    rw [normalParametrix_normalized_eq g d.coefficients d.domain d.radius n t hgap,
      abs_mul, abs_of_pos (Real.exp_pos _), sub_sub_cancel]
    exact (mul_le_mul_of_nonneg_left hamp (Real.exp_pos _).le).trans
      ((mul_le_mul_of_nonneg_right he (le_max_left _ _)).trans_eq (one_mul _))
  have hrem := hF.normalized_bound hta hτ x y
  have hnorm :
      |Pseudolocality.normalizedTerminalDensity n K x t (t - s) y| ≤ C := by
    have htriangle := abs_add_le
      (Pseudolocality.normalizedTerminalDensity n K x t (t - s) y -
        Pseudolocality.normalizedTerminalDensity n
          (Pseudolocality.atlasParametrix basis g J₀ J d n) x t (t - s) y)
      (Pseudolocality.normalizedTerminalDensity n
        (Pseudolocality.atlasParametrix basis g J₀ J d n) x t (t - s) y)
    rw [sub_add_cancel] at htriangle
    have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hgap.le hcap (n + 1)) hD
    change |Pseudolocality.normalizedTerminalDensity n K x t (t - s) y -
      Pseudolocality.normalizedTerminalDensity n
        (Pseudolocality.atlasParametrix basis g J₀ J d n) x t (t - s) y| ≤
        D * (t - s) ^ (n + 1) at hrem
    dsimp only [C]
    linarith
  change |(4 * Real.pi * (t - s)) ^ ((n : ℝ) / 2) * K x t y (t - (t - s))| ≤ C at hnorm
  rw [sub_sub_cancel, abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos (by positivity) _),
    Real.mul_rpow (by positivity) hgap.le] at hnorm
  apply (le_div_iff₀ hπ).mpr
  simpa only [n, mul_assoc, mul_comm, mul_left_comm] using hnorm

private theorem uniform_normalized_bound_of_innerProduct
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ C ≥ 0, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * |K x t y s| ≤ C := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  obtain ⟨ε, hε, G, hG, he⟩ := exists_contMDiffOn_metric_family_extension a b hab.le g hg
  have hcollar : Icc (a - ε / 2) (b + ε / 2) ⊆ Ioo (a - ε) (b + ε) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨d⟩ := exists_normalParametrixAtlas (stdOrthonormalBasis ℝ E) G isOpen_Ioo hG
    (fun _ _ => 0) contMDiffOn_const hcollar
  have hKJ : Icc a b ⊆ Ioo (a - ε / 2) (b + ε / 2) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hGloc : MetricFamilyLocallySmoothOn G a b := by
    intro p hp
    have hp' : p ∈ Ioo (a - ε) (b + ε) ×ˢ univ :=
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, mem_univ _⟩
    exact ⟨_, (isOpen_Ioo.prod isOpen_univ).mem_nhds hp',
      fun q => (G q.1).inner q.2, hG, fun _ _ _ => rfl⟩
  have hKG : IsEvolvingHeatKernel G a b K := hK.congr_metric (fun t ht => he t ht)
  exact atlasKernel_uniform_normalized_bound (stdOrthonormalBasis ℝ E) G d hab hKJ hGloc hKG

end InnerProduct

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- On a fixed compact locally smooth metric slab, the supplied full kernel has
one normalized absolute bound before both times and both spatial poles are
chosen. The constant may depend on the metric slab; this is the finite starting
bound for bootstrap arguments, not a dimensional estimate. -/
theorem IsEvolvingHeatKernel.exists_uniform_normalized_bound
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ C ≥ 0, ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x y : M,
      (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) * |K x t y s| ≤ C := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G : ℝ → SmoothRiemannianMetric J M := fun t => modelChangeMetric e (g t)
  let Φ : M ≃ₘ⟮I, J⟯ M := e.toTransContinuousLinearEquiv I M
  have hG : MetricFamilyLocallySmoothOn G a b := modelChangeMetric_locallySmooth e hab hg
  have hKG : IsEvolvingHeatKernel G a b K :=
    hK.identity_model_pullback hab hg Φ.symm (fun _ => rfl)
  simpa only [← hdim] using uniform_normalized_bound_of_innerProduct hKG hab hG

end RicciFlow.Analysis.Heat.Evolving
