import IndexTheory.Geometry.CompactRiemannianMetric
import IndexTheory.DeRham.SmoothContinuousRelative
import IndexTheory.DeRham.SmoothFundamentalClass
import IndexTheory.DeRham.SmoothFundamentalClassUniqueness

noncomputable section

open Manifold DifferentialGeometry CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

namespace IndexTheory.DeRham

section Comparison

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]

private abbrev singularRelativeChains (A : Set M) :=
  DifferentialGeometry.Homology.relativeChainComplex (TopCat.of M) A
    (ModuleCat.of ℝ (ULift.{0} ℝ))

private abbrev singularRelativeProjection (A : Set M) :=
  DifferentialGeometry.Homology.relativeProjection (TopCat.of M) A
    (ModuleCat.of ℝ (ULift.{0} ℝ))

private theorem relativeComparison_projection (A : Opens M) (k : ℕ)
    (c : SmoothChain I M k) :
    (smoothToSingularRelativeChainMap (I := I) A).f k (Submodule.Quotient.mk c) =
      (singularRelativeProjection (A : Set M)).f k (smoothToSingularChain k c) := by
  exact congrArg (fun F => (F.f k).hom c)
    (relProjection_smoothToSingularRelativeChainMap (I := I) A)

private theorem singularRelativeProjection_mem_cycles (A : Opens M) (k : ℕ)
    (z : locRelCycles I (A : Set M) k) :
    (singularRelativeProjection (A : Set M)).f k (smoothToSingularChain k z.1) ∈
      complexCycles (singularRelativeChains (A : Set M)) k := by
  rw [← relativeComparison_projection A k z.1]
  exact complexCycles_map (smoothToSingularRelativeChainMap (I := I) A) k
    ((mk_mem_relCycles_iff z.1).mpr z.2)

private theorem relativeComparison_locRelClass (A : Opens M) (k : ℕ)
    (z : locRelCycles I (A : Set M) k) :
    smoothToSingularRelativeHomologyMap (I := I) A k
      (locRelHomologyEquiv I (A : Set M) k (locRelClass I (A : Set M) k z)) =
      complexCycleClass (singularRelativeChains (A : Set M)) k
        ⟨(singularRelativeProjection (A : Set M)).f k (smoothToSingularChain k z.1),
          singularRelativeProjection_mem_cycles A k z⟩ := by
  let z' : complexCycles (relChainComplex I M (A : Set M)) k :=
    ⟨Submodule.Quotient.mk z.1, (mk_mem_relCycles_iff z.1).mpr z.2⟩
  have h := homologyMap_complexCycleClass
    (C := relChainComplex I M (A : Set M))
    (D := singularRelativeChains (A : Set M))
    (smoothToSingularRelativeChainMap (I := I) A) k z'
  rw [locRelHomologyEquiv_locRelClass]
  refine h.trans ?_
  apply congrArg (complexCycleClass (singularRelativeChains (A : Set M)) k)
  apply Subtype.ext
  exact relativeComparison_projection A k z.1

private theorem locRelHomologyEquiv_absolute (A : Set M) (k : ℕ)
    (z : smoothCycles I M k) :
    locRelHomologyEquiv I A k
      (locRelClass I A k ⟨z.1, smoothCycles_le_locRelCycles A k z.2⟩) =
      HomologicalComplex.homologyMap (relProjection I M A) k (smoothCycleClass k z) := by
  rw [locRelHomologyEquiv_locRelClass]
  change complexCycleClass (relChainComplex I M A) k
    (locRelCyclesToRelCycles (I := I) A k ⟨z.1, smoothCycles_le_locRelCycles A k z.2⟩) =
      HomologicalComplex.homologyMap (relProjection I M A) k
        (complexCycleClass (smoothChainComplex I M) k z)
  exact (homologyMap_complexCycleClass (relProjection I M A) k z).symm

private theorem relativeComparison_absolute (A : Opens M) (k : ℕ)
    (z : smoothCycles I M k) :
    smoothToSingularRelativeHomologyMap (I := I) A k
      (locRelHomologyEquiv I (A : Set M) k
        (locRelClass I (A : Set M) k ⟨z.1, smoothCycles_le_locRelCycles _ _ z.2⟩)) =
      HomologicalComplex.homologyMap (singularRelativeProjection (A : Set M)) k
        (smoothToSingularHomologyMap k (smoothCycleClass k z)) := by
  rw [locRelHomologyEquiv_absolute]
  exact congrArg (fun f => f (smoothCycleClass k z))
    (relProjection_smoothToSingularRelativeHomologyMap (I := I) A k)

end Comparison

section LocalOrientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {m : ℕ} {o : ManifoldOrientation I M (m + 1)}

private theorem smallRadius_le_one {r : ℝ} (hr : r < 1 / ((m : ℝ) + 1)) : r ≤ 1 := by
  have h : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact hr.le.trans h

private abbrev orientedBallExterior (ψ : OrientedBallParam m o) (r : ℝ)
    (hr : r < 1 / ((m : ℝ) + 1)) : Opens M :=
  ⟨(ψ.ballImage r)ᶜ, (ψ.isCompact_ballImage (smallRadius_le_one hr)).isClosed.isOpen_compl⟩

private theorem orientedSimplex_projection_mem_cycles (ψ : OrientedBallParam m o)
    (r : ℝ) (hr : r < 1 / ((m : ℝ) + 1)) :
    (singularRelativeProjection (ψ.ballImage r)ᶜ).f (m + 1) ψ.simplex.toSingularChain ∈
      complexCycles (singularRelativeChains (ψ.ballImage r)ᶜ) (m + 1) := by
  have h := singularRelativeProjection_mem_cycles (orientedBallExterior ψ r hr) (m + 1)
    ⟨Finsupp.single ψ.simplex 1, ψ.simplex_mem_locRelCycles hr⟩
  simpa only [orientedBallExterior, Opens.coe_mk, smoothToSingularChain_single, one_smul] using h

def OrientedBallParam.singularLocalClass (ψ : OrientedBallParam m o)
    (r : ℝ) (hr : r < 1 / ((m : ℝ) + 1)) :
    DifferentialGeometry.Homology.relativeHomology (TopCat.of M) (ψ.ballImage r)ᶜ
      (ModuleCat.of ℝ (ULift.{0} ℝ)) (m + 1) :=
  complexCycleClass (singularRelativeChains (ψ.ballImage r)ᶜ) (m + 1)
    ⟨(singularRelativeProjection (ψ.ballImage r)ᶜ).f (m + 1) ψ.simplex.toSingularChain,
      orientedSimplex_projection_mem_cycles ψ r hr⟩

theorem OrientedBallParam.singularLocalClass_homologyι (ψ : OrientedBallParam m o)
    (r : ℝ) (hr : r < 1 / ((m : ℝ) + 1)) :
    (DifferentialGeometry.Homology.relativeChainComplex (TopCat.of M) (ψ.ballImage r)ᶜ
      (ModuleCat.of ℝ (ULift.{0} ℝ))).homologyι (m + 1) (ψ.singularLocalClass r hr) =
      (DifferentialGeometry.Homology.relativeChainComplex (TopCat.of M) (ψ.ballImage r)ᶜ
        (ModuleCat.of ℝ (ULift.{0} ℝ))).pOpcycles (m + 1)
        ((DifferentialGeometry.Homology.relativeProjection (TopCat.of M) (ψ.ballImage r)ᶜ
          (ModuleCat.of ℝ (ULift.{0} ℝ))).f (m + 1) ψ.simplex.toSingularChain) :=
  complexCycleClass_homologyι _ _ _

private theorem relativeComparison_orientedSimplex (ψ : OrientedBallParam m o)
    (r : ℝ) (hr : r < 1 / ((m : ℝ) + 1)) :
    smoothToSingularRelativeHomologyMap (I := I) (orientedBallExterior ψ r hr) (m + 1)
      (locRelHomologyEquiv I (ψ.ballImage r)ᶜ (m + 1)
        (locRelClass I (ψ.ballImage r)ᶜ (m + 1)
          ⟨Finsupp.single ψ.simplex 1, ψ.simplex_mem_locRelCycles hr⟩)) =
      ψ.singularLocalClass r hr := by
  have h := relativeComparison_locRelClass (orientedBallExterior ψ r hr) (m + 1)
    ⟨Finsupp.single ψ.simplex 1, ψ.simplex_mem_locRelCycles hr⟩
  simpa only [orientedBallExterior, Opens.coe_mk, smoothToSingularChain_single, one_smul,
    OrientedBallParam.singularLocalClass] using h

def IsSingularFundamentalClass (o : ManifoldOrientation I M (m + 1))
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) (m + 1)).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M)) : Prop :=
  ∀ (ψ : OrientedBallParam m o) (r : ℝ) (_ : 0 < r) (hr : r < 1 / ((m : ℝ) + 1)),
    HomologicalComplex.homologyMap
      (DifferentialGeometry.Homology.relativeProjection (TopCat.of M) (ψ.ballImage r)ᶜ
        (ModuleCat.of ℝ (ULift.{0} ℝ))) (m + 1) μ = ψ.singularLocalClass r hr

theorem IsSmoothFundamentalClass.isSingularFundamentalClass
    {μ : smoothSingularHomology I M (m + 1)} (hμ : IsSmoothFundamentalClass o μ) :
    IsSingularFundamentalClass o (smoothToSingularHomologyMap (m + 1) μ) := by
  rcases hμ with ⟨z, rfl, hz⟩
  intro ψ r hr0 hr
  exact (relativeComparison_absolute (orientedBallExterior ψ r hr) (m + 1) z).symm.trans
    ((congrArg (fun η => smoothToSingularRelativeHomologyMap (I := I)
      (orientedBallExterior ψ r hr) (m + 1)
      (locRelHomologyEquiv I (ψ.ballImage r)ᶜ (m + 1) η)) (hz ψ r hr0 hr)).trans
      (relativeComparison_orientedSimplex ψ r hr))

end LocalOrientation

section ComparisonFundamentalClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {m : ℕ}

theorem isSingularFundamentalClass_smoothToSingularHomologyMap_iff
    (o : ManifoldOrientation I M (m + 1)) (μ : smoothSingularHomology I M (m + 1)) :
    IsSingularFundamentalClass o (smoothToSingularHomologyMap (m + 1) μ) ↔
      IsSmoothFundamentalClass o μ := by
  constructor
  · intro hμ
    obtain ⟨z, hz⟩ := smoothCycleClass_surjective (m + 1) μ
    refine ⟨z, hz, ?_⟩
    intro ψ r hr0 hr
    apply (locRelHomologyEquiv I (ψ.ballImage r)ᶜ (m + 1)).injective
    apply (smoothToSingularRelativeHomologyMap_bijective
      (I := I) (orientedBallExterior ψ r hr) (m + 1)).injective
    exact (relativeComparison_absolute (orientedBallExterior ψ r hr) (m + 1) z).trans
      ((congrArg (fun η => HomologicalComplex.homologyMap
        (singularRelativeProjection (ψ.ballImage r)ᶜ) (m + 1)
        (smoothToSingularHomologyMap (m + 1) η)) hz).trans
          ((hμ ψ r hr0 hr).trans (relativeComparison_orientedSimplex ψ r hr).symm))
  · exact IsSmoothFundamentalClass.isSingularFundamentalClass

end ComparisonFundamentalClass

section Compact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {m : ℕ}

theorem isSingularFundamentalClass_deRhamTopFundamentalClass (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M (m + 1)) :
    IsSingularFundamentalClass o (smoothToSingularHomologyMap (m + 1)
      (deRhamTopFundamentalClass g o)) :=
  (isSingularFundamentalClass_smoothToSingularHomologyMap_iff o _).mpr
    (isSmoothFundamentalClass_deRhamTopFundamentalClass g o)

theorem isSingularFundamentalClass_iff_eq_deRhamTopFundamentalClass
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M (m + 1))
    (μ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℝ) (m + 1)).obj
      (ModuleCat.of ℝ (ULift.{0} ℝ))).obj (TopCat.of M)) :
    IsSingularFundamentalClass o μ ↔
      μ = smoothToSingularHomologyMap (m + 1) (deRhamTopFundamentalClass g o) := by
  obtain ⟨μ, rfl⟩ := (smoothToSingularHomologyMap_bijective_of_compactSpace I (m + 1)).surjective μ
  rw [isSingularFundamentalClass_smoothToSingularHomologyMap_iff,
    isSmoothFundamentalClass_iff_eq_deRhamTopFundamentalClass g o]
  exact (smoothToSingularHomologyMap_bijective_of_compactSpace I (m + 1)).injective.eq_iff.symm

theorem existsUnique_isSingularFundamentalClass
    (o : ManifoldOrientation I M (m + 1)) : ∃! μ, IsSingularFundamentalClass o μ := by
  obtain ⟨g⟩ := IndexTheory.Geometry.nonempty_smoothRiemannianMetric_of_compactSpace
    (I := I) (M := M)
  refine ⟨smoothToSingularHomologyMap (m + 1) (deRhamTopFundamentalClass g o),
    isSingularFundamentalClass_deRhamTopFundamentalClass g o, ?_⟩
  intro μ hμ
  exact (isSingularFundamentalClass_iff_eq_deRhamTopFundamentalClass g o μ).mp hμ

end Compact

end IndexTheory.DeRham
