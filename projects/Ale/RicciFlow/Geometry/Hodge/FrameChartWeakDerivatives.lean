/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameSobolevCoefficients
import DifferentialGeometry.Analysis.Elliptic.Regularity.ChartPushed.WeakPartialOnVolume
/-!
# Actual local weak derivatives of completed form coefficients

The actual normalized coefficients of geometric frame H1 forms enter the pinned
scalar chart theory. The canonical uniform scalar derivative bound supplies a
continuous linear partial map, with a bound independent of the form degree and
coefficient index. Its representatives are locally in Lebesgue L2 and satisfy
the actual distributional identity for the measured coefficient values.

The chart functions include the pinned partition-of-unity cutoff. These are not
raw uncut coordinate coefficients. No second-order regularity or smoothness of
a weak Hodge solution is claimed here. The model may have dimension zero.
-/

noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff BigOperators InnerProductSpace
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm Analysis.Laplacian Integral.Measure Analysis.Sobolev.Chart
  Analysis.Laplacian.H1ComplWeakPartialLimit Analysis.Laplacian.H1ComplGradientH1LipschitzBound
  Analysis.Laplacian.ChartPushedWeakPartialOnVolume
  Analysis.Laplacian.H1ComplGradientLipschitz Analysis.Laplacian.H1ComplGradientChartBridge
open Analysis.Laplacian.ChartBilinearH1Compl
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

/-- Actual localized chart partial on the geometric form H1 completion. -/
def coefficientChartPartial (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (k : ℕ) (v : Fin k → ι) (a : M) (j : Fin (Module.finrank ℝ E)) :
    FrameH1 g X k →L[ℝ] Lp ℝ 2
      ((chartPulledWeightedMeasure (I := I) g a).restrict (chartTargetEuclid (I := I) a)) :=
  (H1ComplPartialCLM g a j (chartPushedPartialLipschitzCanonical g a j)).comp
    ((PiLp.proj 2 (fun _ : Fin k → ι => H1Compl g) v).comp
      (coefficientH1Isometry g X hframe horth k).toContinuousLinearMap)

/-- The scalar chart bound is unchanged by degree or coefficient index. -/
theorem coefficientChartPartial_norm_le (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) (a : M)
    (j : Fin (Module.finrank ℝ E)) :
    ‖coefficientChartPartial g X hframe horth k v a j u‖ ≤
      ‖H1ComplPartialCLM g a j (chartPushedPartialLipschitzCanonical g a j)‖ * ‖u‖ := by
  apply (H1ComplPartialCLM g a j
    (chartPushedPartialLipschitzCanonical g a j)).le_opNorm
      (coefficientH1Isometry g X hframe horth k u v) |>.trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (PiLp.norm_apply_le (coefficientH1Isometry g X hframe horth k u) v).trans_eq
    ((coefficientH1Isometry g X hframe horth k).norm_map u)

/-- The actual chart partial is locally square integrable for Euclidean volume. -/
theorem coefficientChartPartial_locally_memLp (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) (a : M)
    (j : Fin (Module.finrank ℝ E)) {K : Set EuclN} (hK : IsCompact K)
    (hKa : K ⊆ chartTargetEuclid (I := I) a) :
    MemLp (coefficientChartPartial g X hframe horth k v a j u : EuclN → ℝ) 2
      ((volume : Measure EuclN).restrict K) :=
  chartPushedWeakPartialLp_locally_memLp g a j
    (coefficientH1Isometry g X hframe horth k u v) hK hKa

/-- Actual distribution derivative of the localized measured geometric coefficient. -/
theorem coefficientChartPartial_hasWeakPartialDeriv (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (u : FrameH1 g X k) (v : Fin k → ι) (a : M)
    (j : Fin (Module.finrank ℝ E)) {Ω K : Set EuclN} (hΩ : IsOpen Ω)
    (hK : IsCompact K) (hΩK : Ω ⊆ K) (hKa : K ⊆ chartTargetEuclid (I := I) a) :
    DeGiorgi.HasWeakPartialDeriv j
      (coefficientChartPartial g X hframe horth k v a j u : EuclN → ℝ)
      (chartPushed (chartAtlasPOU I M) a (zeroFormL2ToLp g
        (coefficientL2Isometry g X hframe horth k (FrameH1.value g X k u) v) : M → ℝ)) Ω := by
  rw [← coefficientH1Isometry_value g X hframe horth u v]
  exact hasWeakPartialDeriv_chartPushedWeakPartialLp_on_compact g a j
    (coefficientH1Isometry g X hframe horth k u v) hΩ hK hΩK hKa

/-- On smooth forms the chart partial represents the actual classical localized partial. -/
theorem coefficientChartPartial_smooth_ae (g : SmoothRiemannianMetric I M)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (horth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    {k : ℕ} (α : DifferentialForm I M k) (v : Fin k → ι) (a : M)
    (j : Fin (Module.finrank ℝ E)) :
    (coefficientChartPartial g X hframe horth k v a j (toFrameH1 g X k α) : EuclN → ℝ)
      =ᵐ[(chartPulledWeightedMeasure (I := I) g a).restrict (chartTargetEuclid (I := I) a)]
      chartPushedPartial g a j ((Real.sqrt (k.factorial : ℝ))⁻¹ •
        zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm (formCoefficient X α v))) := by
  change (chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j)
    (coefficientH1Isometry g X hframe horth k (toFrameH1 g X k α) v) : EuclN → ℝ) =ᵐ[_] _
  rw [coefficientH1Isometry_smooth]
  change (chartPushedWeakPartialLp g a j (chartPushedPartialLipschitzCanonical g a j)
    ((Real.sqrt (k.factorial : ℝ))⁻¹ • smoothToH1Compl g
      (zeroFormSmoothScalarEquiv g (zeroFormLinearEquiv.symm (formCoefficient X α v)))) :
        EuclN → ℝ) =ᵐ[_] _
  rw [← map_smul]
  exact chartPushedWeakPartialLp_smoothToH1Compl_eq_partial g a j _
end DifferentialGeometry.Geometry.Hodge.Frame
