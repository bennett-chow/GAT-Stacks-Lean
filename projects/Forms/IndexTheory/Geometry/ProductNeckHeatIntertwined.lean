import IndexTheory.Geometry.ProductNeckHeatSide
import IndexTheory.Geometry.APSHeatIntertwiners

/-! # Eigenspace intertwiners for the actual product-neck heat side -/
noncomputable section
open Set Filter Topology MeasureTheory Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff BoundedContinuousFunction
namespace IndexTheory.A4Geom
open Collar
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle (𝓡 4) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold (𝓡 4) M] [CompleteSpace M]
private abbrev intertwinerTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace (𝓡 4) x)
variable [intertwinerTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
  (W : Whitney.Data Euclidean4 M) (g : SmoothRiemannianMetric (𝓡 4) M)
  (o : ManifoldOrientation (𝓡 4) M 4)
  (h : SmoothRiemannianMetric (𝓡 3) Y) (oY : ManifoldOrientation (𝓡 3) Y 3)
  (c : PartialDiffeomorph ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) (Y × ℝ) M ∞)
  (χ : C^∞⟮(𝓡 3).prod 𝓘(ℝ, ℝ), Y × ℝ; 𝓘(ℝ), ℝ⟯) (hχ : tsupport χ ⊆ c.source)
  (K : Set M) [CompactSpace K]
private local instance : TopologicalSpace.MetrizableSpace M :=
  Manifold.metrizableSpace (𝓡 4) M
private local instance : SecondCountableTopology M :=
  ChartedSpace.secondCountable_of_sigmaCompact Euclidean4 M
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
local notation "volM" => riemannianVolumeMeasure (I := 𝓡 4) (M := M) g


private local instance : IsFiniteMeasure (Measure.comap (Subtype.val : K → M) volM) := by
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hK : IsCompact K := isCompact_iff_compactSpace.mpr inferInstance
  let := IsFiniteMeasureOnCompacts.comap' volM
    (continuous_subtype_val : Continuous (Subtype.val : K → M))
    (MeasurableEmbedding.subtype_coe hK.isClosed.measurableSet)
  infer_instance

variable (WY : Whitney.Data (EuclideanSpace ℝ (Fin 3)) Y)
  (hEnorm : IsMetricNorm g) {ε : ℝ} (hε : 0 < ε)
  (hsrc : univ ×ˢ Ioo (-ε) ε ⊆ c.source)
  (hside : ∀ y t, t ∈ Ioo (-ε) ε → (c (y,t) ∈ K ↔ t ≤ 0))
  (hfr : frontier K ⊆ c '' (univ ×ˢ Ioo (-ε) ε))
  (hc : IsometricNeckOn c h oY g o (univ ×ˢ Ioo (-ε) ε))
  (hχV : tsupport χ ⊆ univ ×ˢ Ioo (-ε) ε)
  (hχU : ∀ p ∈ univ ×ˢ Ioo (-(ε/4)) (ε/4), χ p = 1)

local notation "Hs" => productNeckHeatSide W g o h oY c χ hχ K WY hEnorm hε hsrc hside hfr hc hχV hχU

/-- The actual product-neck signature heat pair has the eigenspace intertwiners at every
dyadic time required by the corrected McKean–Singer formula. -/
theorem productNeckHeatSide_intertwined
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (1/8)) (hτT : τ ∈ Ioo 0 (Hs).T) :
    (Hs).Intertwined hτT := by
  intro n
  have hn : τ / 2^n ∈ Ioo 0 ((Hs).T/2) := by
    change τ / 2^n ∈ Ioo 0 ((1/4)/2)
    convert LeviMcKeanSinger.pow_mem hτ n using 1; norm_num
  exact heatIntertwiners_apsCores W K g o h oY c hε hsrc hside hfr χ hχ hc hχV
    (isOpen_univ.prod isOpen_Ioo) (fun y => ⟨mem_univ y,by constructor <;> linarith⟩)
    hχU (Hs).H₁ (Hs).D₁ (Hs).H₂ (Hs).D₂ hn (LeviMcKeanSinger.pow_mem hτT n)
    hn (LeviMcKeanSinger.pow_mem hτT n)

end IndexTheory.A4Geom
end
