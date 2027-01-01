/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.NormalResidualPointwise
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# The original endpoint-safe residual of the retained atlas parametrix

Every finite truncation is jointly smooth at positive gaps, including genuine
outer endpoint germs. Its original within-time residual equals the actual
geometric residual and satisfies the prescribed pointwise power under the
unchanged local metric hypothesis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold ENNReal
open DifferentialGeometry HeatParametrix
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [NeZero (Module.finrank ℝ E)]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
private theorem atlasParametrix_smooth_germ
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (N : ℕ)
    {p : (ℝ × M) × (ℝ × M)} (ht : p.1.1 ∈ J) (hst : p.2.1 < p.1.1) :
    ∃ U ∈ 𝓝 p, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      𝓘(ℝ, ℝ) ∞ (kernelUncurry (atlasParametrix basis g J₀ J d N)) U := by
  let F (q : (ℝ × M) × (ℝ × M)) : ℝ × (M × M) := (q.1.1, q.2.2, q.1.2)
  let R (q : (ℝ × M) × (ℝ × M)) := (q.2.1, F q)
  have hF : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (𝓘(ℝ, ℝ).prod (I.prod I)) ∞ F :=
    contMDiff_fst.fst.prodMk (contMDiff_snd.snd.prodMk contMDiff_fst.snd)
  have hR : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I))
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (I.prod I))) ∞ R := contMDiff_snd.fst.prodMk hF
  by_cases hp : F p ∈ d.domain
  · let U := {q : (ℝ × M) × (ℝ × M) | q.2.1 < q.1.1 ∧ F q ∈ d.domain}
    have hU : IsOpen U := (isOpen_lt continuous_snd.fst continuous_fst.fst).inter
      (d.isOpen_domain.preimage hF.continuous)
    refine ⟨U, hU.mem_nhds ⟨hst, hp⟩, ?_⟩
    intro q hq
    have hχ := ((contMDiffOn_normalCutoff_interior g d.isOpen_domain d.radius
      d.smooth_phase).contMDiffAt (d.isOpen_domain.mem_nhds hq.2)).comp q hF.contMDiffAt
    have hsum := contMDiffAt_normalGaussianSum g d.coefficients N (p := R q) hq.1
      (d.smooth_phase.contMDiffAt (d.isOpen_domain.mem_nhds hq.2))
      (fun j _ => (d.smooth_coefficients j).contMDiffAt (d.isOpen_domain.mem_nhds hq.2))
    exact (hχ.mul (hsum.comp q hR.contMDiffAt)).contMDiffWithinAt
  · have hz : kernelUncurry (atlasParametrix basis g J₀ J d N) =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(d.cutoff_zero (F p) (d.full_base p.1.1 ht p.2.2) hp).comp_tendsto
        hF.continuous.continuousAt] with q hq
      change normalCutoff g d.domain d.radius (F q) = 0 at hq
      change normalCutoff g d.domain d.radius (F q) * _ = 0
      rw [hq, zero_mul]
    obtain ⟨U, hU, he⟩ := eventually_iff_exists_mem.mp hz
    exact ⟨U, hU, (contMDiffOn_const (c := (0 : ℝ))).congr he⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- The retained parametrix satisfies the exact original joint smoothness
contract for every order, without a regularity assumption on off-slab metrics. -/
theorem atlasParametrix_kernelSmoothOn
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a b : ℝ} (hKJ : Icc a b ⊆ J) :
    KernelSmoothOn (I := I) (atlasParametrix basis g J₀ J d N) a b := by
  intro p hp
  obtain ⟨U, hU, hs⟩ := atlasParametrix_smooth_germ basis g d N
    (hKJ ⟨hp.1.trans hp.2.1.le, hp.2.2⟩) hp.2.1
  exact ⟨U, hU, _, hs, fun _ _ => rfl⟩

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)] in
/-- The endpoint-safe residual is the actual geometric residual, including at
the final time. The within derivative is justified on a nondegenerate interval. -/
theorem atlasParametrix_forwardResidual_eq
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (N : ℕ)
    {s t b : ℝ} (ht : t ∈ J) (hst : s < t) (htb : t ≤ b) (x y : M) :
    forwardResidual g (atlasParametrix basis g J₀ J d N) b x t y s =
      coefficientHeatOperator g (fun _ _ => 0)
        (normalParametrix g d.coefficients d.domain d.radius N s) (t, y, x) := by
  obtain ⟨U, hU, hP⟩ := atlasParametrix_smooth_germ basis g d N
    (p := ((t, x), (s, y))) ht hst
  have hmap : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) ∞
      (fun r : ℝ => ((r, x), (s, y))) t :=
    (contMDiffAt_id.prodMk contMDiffAt_const).prodMk contMDiffAt_const
  have hdiff := ((hP.contMDiffAt hU).comp t hmap).contDiffAt.differentiableAt (by simp)
  have he := hdiff.hasDerivAt.hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (hst.trans_le htb) t ⟨hst.le, htb⟩)
  simpa only [forwardResidual, atlasParametrix, kernelUncurry, Function.comp_def,
    coefficientHeatOperator, sliceLaplacian, zero_mul, add_zero] using
    congrArg (fun v => v - sliceLaplacian g t
      (fun z => normalParametrix g d.coefficients d.domain d.radius N s (t, y, z)) x) he

omit [NeZero (Module.finrank ℝ E)] in
/-- The exact original pointwise residual predicate is produced for every
finite order from the unchanged atlas and local metric data. -/
theorem atlasParametrix_residualBound
    (basis : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
    (g : ℝ → SmoothRiemannianMetric I M) {J₀ J : Set ℝ}
    (d : NormalParametrixAtlas basis g (fun _ _ => 0) J₀ J) (N : ℕ)
    {a b : ℝ} (hab : a ≤ b) (hKJ : Icc a b ⊆ J)
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ∃ A ≥ 0, ∀ h₀ : ℝ, ResidualBound g (atlasParametrix basis g J₀ J d N) a b N A h₀ := by
  obtain ⟨A, hA, hb⟩ := d.residual_pointwise_bound_of_locallySmooth basis g N hab hKJ hg
  refine ⟨A, hA, ?_⟩
  intro h₀ s t has hst htb _ x y
  rw [atlasParametrix_forwardResidual_eq basis g d N (hKJ ⟨has.trans hst.le, htb⟩) hst htb]
  exact hb s t has hst htb x y

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
