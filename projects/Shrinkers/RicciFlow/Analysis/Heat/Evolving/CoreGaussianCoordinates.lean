/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CorePartialMetric
import RicciFlow.Geometry.Exponential.CoreRescaling
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-! # Convert the retained normal-coordinate limit to the original exponential -/
noncomputable section
open Set Function Manifold DifferentialGeometry Filter HeatParametrix
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open RicciFlow.Geometry.Exponential RicciFlow.Topology.Manifold RicciFlow.Geometry.Metric
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NeZero (Module.finrank ℝ F)]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]

/-- A Gaussian limit in the retained core coordinates is exactly the Gaussian
limit in the original metric's actual exponential coordinates. The differential
is an isometry, so the same metric tangent radius is used on both sides. -/
theorem core_normal_gaussian_to_original
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (G : SmoothRiemannianMetric J N) (hG : RiemannianMetricComplete G)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (p : U)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U)
    {K : KernelFunction N} {a T R : ℝ} (hR : 0 ≤ R)
    (hlim : let e := corePartialDiffeomorph U V Φ p.val (Φ p).val
      TendstoUniformlyOn
        (fun τ (v : TangentSpace I p.val) => (4 * Real.pi * τ) ^
          ((Module.finrank ℝ E : ℝ) / 2) * K (Φ p).val T
            (e (expMap g p.val (Real.sqrt τ • v))) (T - τ))
        (fun v => Real.exp (-g.inner p.val v v / 4))
        (𝓝[Ioc (0 : ℝ) (T - a)] 0) {v | g.inner p.val v v ≤ R ^ 2}) :
    TendstoUniformlyOn
      (fun τ (w : TangentSpace J (Φ p).val) => normalizedTerminalDensity (Module.finrank ℝ F)
        K (Φ p).val T τ (expMap G (Φ p).val (Real.sqrt τ • w)))
      (fun w => Real.exp (-G.inner (Φ p).val w w / 4))
      (𝓝[Ioc (0 : ℝ) (T - a)] 0) {w | G.inner (Φ p).val w w ≤ R ^ 2} := by
  let e := corePartialDiffeomorph U V Φ p.val (Φ p).val
  let A : E ≃L[ℝ] F := Φ.mfderivToContinuousLinearEquiv (by decide) p
  have hd : mfderiv I J e p.val = A.toContinuousLinearMap :=
    mfderiv_corePartialDiffeomorph U V Φ p.val (Φ p).val p
  have hepoint : e p.val = (Φ p).val := by
    change (Subtype.val : U → M).extend (fun z : U => (Φ z).val)
      (fun _ => (Φ p).val) p.val = _
    exact Subtype.val_injective.extend_apply _ _ p
  have hpres := corePartialDiffeomorph_preserves_inner g G U V Φ p.val (Φ p).val hmetric
  have hinner (v : E) : g.inner p.val v v = G.inner (Φ p).val (A v) (A v) := by
    have h := hpres p.val p.property v v
    rw [hepoint, hd] at h
    exact h
  have hinv (w : F) : g.inner p.val (A.symm w) (A.symm w) = G.inner (Φ p).val w w := by
    simpa only [A.apply_symm_apply] using hinner (A.symm w)
  have hn : Module.finrank ℝ E = Module.finrank ℝ F := A.toLinearEquiv.finrank_eq
  have hnat := eventually_scaled_exp_map_partialIso g hg G hG e U Subset.rfl hpres
    p.val p.property hR
  have hfilter : 𝓝[Ioc (0 : ℝ) (T - a)] 0 ≤ 𝓝[>] (0 : ℝ) :=
    nhdsWithin_mono _ (fun _ h => h.1)
  have huni := (hlim.comp (fun w : TangentSpace J (Φ p).val => A.symm (show F from w))).mono
    (show {w : TangentSpace J (Φ p).val | G.inner (Φ p).val w w ≤ R ^ 2} ⊆
      (fun w : TangentSpace J (Φ p).val => A.symm (show F from w)) ⁻¹'
        {v : TangentSpace I p.val | g.inner p.val v v ≤ R ^ 2} from by
      intro w hw
      change g.inner p.val (A.symm w) (A.symm w) ≤ R ^ 2
      erw [hinv]
      exact hw)
  have huni' := huni.congr_right (g := fun w => Real.exp (-G.inner (Φ p).val w w / 4))
    (fun w _ => by
      change Real.exp (-g.inner p.val (A.symm w) (A.symm w) / 4) = _
      erw [hinv])
  apply huni'.congr
  filter_upwards [hnat.filter_mono hfilter] with τ hτ w hw
  have hb : g.inner p.val (A.symm w) (A.symm w) ≤ R ^ 2 := by erw [hinv]; exact hw
  have he := hτ (A.symm w) hb
  rw [hepoint, hd] at he
  change e (expMap g p.val (Real.sqrt τ • (A.symm w))) =
    expMap G (Φ p).val (Real.sqrt τ • (A (A.symm w))) at he
  erw [A.apply_symm_apply] at he
  change (4 * Real.pi * τ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
    K (Φ p).val T (e (expMap g p.val (Real.sqrt τ • (A.symm w)))) (T - τ) = _
  rw [he, hn]
  rfl

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
