/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.OpenIntrinsicEnergy


/-! # Restricting the original radial-energy integration set

A locally smooth ambient distance potential and a compact containing window
control its directional energy on any smaller original-source integration set.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Directional energy on any original-source subset of a smaller ambient ball
is bounded by the actual intrinsic radial energy at its center. -/
theorem integral_restrictOpen_gradient_direction_le_intrinsicRadialEnergy
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M) (p : U)
    {s R : ℝ} (hR : 0 < R) (hsR : s < R)
    (hcompact : IsCompact (riemannianClosedBallOf g p.val R))
    (hball : riemannianBallOf g p.val R ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p.val q).toReal ^ 2)
      (riemannianBallOf g p.val R))
    {S : Set U} (hS : S ⊆ Subtype.val ⁻¹' riemannianBallOf g p.val s) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    ∀ {n : ℕ} {u : U → Fin n → ℝ}
      (hu : ∀ a, MemW1pIntrinsicWitness (g.restrictOpen U) 2 (fun q => u q a)),
    let Y := restrictOpenTangentField U (gradFun g
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p.val q).toReal ^ 2))
    IntegrableOn (weakIntrinsicDirectionalEnergyDensity hu Y) S
      (riemannianVolumeMeasure I U (g.restrictOpen U)) ∧
    (∫ q in S, weakIntrinsicDirectionalEnergyDensity hu Y q
      ∂riemannianVolumeMeasure I U (g.restrictOpen U)) ≤ intrinsicRadialEnergy hu p s := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  intro _ n u hu Y
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p.val q).toReal ^ 2
  have ho : IsOpen (riemannianBallOf g p.val R) :=
    isOpen_lt (continuous_riemannianEDist g p.val) continuous_const
  have hc : IsCompact (riemannianClosedBallOf g p.val s) :=
    hcompact.of_isClosed_subset (Geometry.Metric.isClosed_riemannianClosedBallOf g p.val s)
      (riemannianClosedBallOf_mono g p.val hsR.le)
  have hco : riemannianClosedBallOf g p.val s ⊆ riemannianBallOf g p.val R :=
    fun _ hq => hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hsR)
  have hcu : riemannianClosedBallOf g p.val s ⊆ U := hco.trans hball
  have hcucompact : IsCompact ((Subtype.val : U → M) ⁻¹' riemannianClosedBallOf g p.val s) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by simpa using hcu)
  have hY := contMDiffOn_restrictOpenTangentField U (gradFun g f)
    (show ContMDiffOn I I.tangent ∞ (fun q =>
      (⟨q, gradFun g f q⟩ : TangentBundle I M)) (riemannianBallOf g p.val R) from
        fun q hq => (gradientFun_contMDiffAt g (hf.contMDiffAt (ho.mem_nhds hq))).contMDiffWithinAt)
  have hi := integrableOn_weakIntrinsicDirectionalEnergyDensity
    (I := I) (g := g.restrictOpen U) hu Y hcucompact (ho.preimage continuous_subtype_val)
    (fun q hq => hco hq) hY
  have hb : IntegrableOn (weakIntrinsicDirectionalEnergyDensity hu Y)
      ((Subtype.val : U → M) ⁻¹' riemannianBallOf g p.val s)
      (riemannianVolumeMeasure I U (g.restrictOpen U)) :=
    hi.mono_set fun q hq =>
      (show riemannianEDistOf g p.val q.val ≤ ENNReal.ofReal s from hq.le)
  refine ⟨hb.mono_set hS, ?_⟩
  have hm := setIntegral_mono_set hb
    (Filter.Eventually.of_forall (weakIntrinsicDirectionalEnergyDensity_nonneg hu Y))
    (Filter.Eventually.of_forall fun q hq => hS hq)
  have hsball : riemannianBallOf g p.val s ⊆ U :=
    (riemannianBallOf_mono g p.val hsR.le).trans hball
  have hsm : MeasurableSet (riemannianBallOf g p.val s) :=
    (isOpen_lt (continuous_riemannianEDist g p.val) continuous_const).measurableSet
  have he := setIntegral_restrictOpen g U hsm hsball
    ((Subtype.val : U → M).extend (weakIntrinsicDirectionalEnergyDensity hu Y) 0)
  simp only [Subtype.val_injective.extend_apply] at he
  rw [he] at hm
  exact hm.trans_eq
    (integral_gradient_direction_restrictOpen_eq_intrinsicRadialEnergy g U p hsR.le hball hf hu)

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
