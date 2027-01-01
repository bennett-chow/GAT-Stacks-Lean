import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.FundamentalGroup
import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.FixedPoint
import RicciFlow.CheegerNaber2015.CodimensionTwo.Flat.SimplyConnected
import DifferentialGeometry.Topology.VanKampen.SimplyConnectedUnion

/-! Global Euclidean rigidity of complete flat manifolds with Euclidean volume growth. -/

noncomputable section
open Bundle Manifold MeasureTheory Set
open scoped Topology ENNReal Manifold ContDiff

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.Topology Geometry.Riemannian.Topology.UniversalCover
  Geometry.Riemannian.BonnetMyers Geometry.Curvature Geometry.Connection Integral.Measure

local notation "Euc" n => EuclideanSpace ℝ (Fin n)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A complete connected flat manifold of Euclidean volume growth has
trivial fundamental group. Its finite deck group fixes a Euclidean orbit
centroid after identifying the flat universal cover with Euclidean space. -/
theorem simplyConnectedSpace_of_complete_flat_volume_growth (g : SmoothRiemannianMetric I M)
    (hg : RiemannianMetricComplete g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (LeviCivita g) x X Y Z = 0)
    (p : M) {v : ℝ} (hv : 0 < v) (hvol : ∀ R : ℝ, 0 < R →
      ENNReal.ofReal (v * R ^ Module.finrank ℝ E) ≤ riemannianVolumeMeasure I M g
        (riemannianBallOf g p R)) : SimplyConnectedSpace M := by
  have hRic : RicciBoundedBelow g 0 := by
    intro x w
    simp only [ricciTensor_apply_basisSum, hR, map_zero, Finsupp.zero_apply,
      Finset.sum_const_zero, zero_mul, le_refl]
  let : Inhabited M := ⟨p⟩
  let : LocallyPathConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace H M
  let : SemilocallySimplyConnectedSpace M := manifold_semilocallySimplyConnectedSpace (I := I)
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : Finite (FundamentalGroup M (default : M)) :=
    finite_fundamentalGroup_of_ricciBoundedBelow_zero_volume_growth g hg hRic p hv hvol
  let X := UniversalCover M
  let ĝ := liftedMetric (I := I) g
  let : RegularSpace X := uc_regularSpace (M := M) I
  let : PseudoMetricSpace X := ĝ.toPseudoMetricSpace
  have hRX (z : X) (a b c : TangentSpace I z) :
      riemannOp (LeviCivita ĝ) z a b c = 0 := by
    rw [riemannOp_lifted_natural g z a b c (chartRiemannBasisIdentity_holds ĝ z)
      (chartRiemannBasisIdentity_holds g (proj z))]
    exact hR (proj z) a b c
  let x : X := ⟨p, Path.Homotopic.Quotient.refl p⟩
  obtain ⟨J, hJ⟩ := exists_euclidean_diffeomorph_of_simplyConnected_flat ĝ
    (liftedMetric_complete g hg) hRX x
  let e : (Euc (Module.finrank ℝ E)) ≃ᵢ X := ⟨J.toEquiv, fun z w => by
    rw [ĝ.toPseudoMetricSpace_edist]
    exact edistOf_euclidean_diffeomorph ĝ J hJ z w⟩
  let D (a : FundamentalGroup M (default : M)) : X ≃ᵢ X :=
    ⟨(deckDiffeo (I := I) a).toEquiv, by
      intro z w
      rw [ĝ.toPseudoMetricSpace_edist, ĝ.toPseudoMetricSpace_edist]
      exact universalCover_deck_isometry_of_liftedMetric g a z w⟩
  let T (a : FundamentalGroup M (default : M)) := e.trans ((D a).trans e.symm)
  obtain ⟨z, hz⟩ := CheegerNaber2015.exists_fixedPoint_finite_isometries T (by
    intro a b y
    change e.symm (D a (e (e.symm (D b (e y))))) = e.symm (D (a * b) (e y))
    rw [e.apply_symm_apply]
    exact congrArg e.symm (mul_smul a b (e y : UniversalCover M)).symm)
  have hone (a : FundamentalGroup M (default : M)) : a = 1 := by
    apply (deckAct_eq_self_iff (e z)).mp
    have hh := congrArg e (hz a)
    change e (e.symm (D a (e z))) = e z at hh
    rwa [e.apply_symm_apply] at hh
  let : PathConnectedSpace M := (pathConnectedSpace_iff_connectedSpace).mpr inferInstance
  apply (Topology.VanKampen.simplyConnectedSpace_iff_fundamentalGroup_subsingleton M p).mpr
  exact ⟨fun a b => (hone a).trans (hone b).symm⟩

/-- Positive Euclidean-order volume growth rules out every nontrivial flat
quotient. The conclusion is a smooth global isometry to ordinary Euclidean space. -/
theorem exists_euclidean_diffeomorph_of_complete_flat_volume_growth
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hR : ∀ x (X Y Z : TangentSpace I x), riemannOp (LeviCivita g) x X Y Z = 0)
    (p : M) {v : ℝ} (hv : 0 < v) (hvol : ∀ R : ℝ, 0 < R →
      ENNReal.ofReal (v * R ^ Module.finrank ℝ E) ≤ riemannianVolumeMeasure I M g
        (riemannianBallOf g p R)) :
    ∃ J : Diffeomorph 𝓘(ℝ, Euc (Module.finrank ℝ E)) I (Euc (Module.finrank ℝ E)) M ∞,
      Diffeomorph.pullbackMetricCross g J = Geometry.standardEuclideanMetric _ := by
  let : SimplyConnectedSpace M :=
    simplyConnectedSpace_of_complete_flat_volume_growth g hg hR p hv hvol
  exact exists_euclidean_diffeomorph_of_simplyConnected_flat g hg hR p

end DifferentialGeometry
