import IndexTheory.Index.ActualRetainedInteriorEmbedding
import IndexTheory.Index.ActualRetainedInteriorConsumer
import IndexTheory.Index.OpenEmbeddingLocalOrientation
import IndexTheory.Index.LocalHomologyDimension
import IndexTheory.Index.ComplexProjectiveAtlas
import IndexTheory.Index.ComplexProjectiveDiskAttachment
import Mathlib.Tactic.Linter

/-!
# The actual irreducible SW locus is not an oriented manifold

This works in the original Coulomb-slice SW model, at a regular parameter `p`, with:
- an onto Dirac operator;
- finite-dimensional kernel `K = ker D_p`, with `dim_ℂ K = m + 1`;
- a compact solution fibre.

Let `Y` be Codex's open irreducible locus `IrreducibleQuotientManifold.openLocus`: the
orbits of physically nonzero solutions in the orbit quotient of the full original solution
fibre under the original phase action. Then:

- `no_oriented_irreducible_locus`: `Y` carries no charted-space structure modelled on a
  finite-dimensional real normed space together with a locally realized local-homology
  orientation of that dimension;
- `no_smoothly_oriented_irreducible_locus`: in particular, `Y` carries no `C¹` atlas with a
  locally constant tangent orientation, in any dimension.

Proof. Fix a small excision radius. The retained interior `U` has the actual proper collar
on `ℙ(K)` (`ActualRetainedCollar`) and embeds openly into `Y`
(`ActualRetainedInteriorEmbedding`).
- Invariance of dimension along the collar (`LocalHomologyDimension`) forces the chart
  dimension to be `2m + 1`.
- An orientation of `Y` restricts to `U` (`OpenEmbeddingLocalOrientation`).
- The framed whole-boundary contradiction then applies to `U` (`FramedConeEndConsumer`).

So Codex's atlas `OriginalIrreducibleManifold.exists_physical_manifold` (built from the
regular-point chart data `PointData`, as in `PhaseIrreducibleManifold.regular_irreducible_manifold`),
together with an orientation of that atlas (S06), is impossible when `ker D_p ≠ 0`
(`ActualPhysicalAtlasObstruction`). Solution compactness (S03) is still a hypothesis.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ActualIrreducibleLocusObstruction
open Set Metric Topology Bundle OrbitPrincipalFiber DifferentialGeometry.Topology
open scoped Manifold ContDiff
open OriginalProductCircleAction ReducibleBlockSplitting ReducibleEquationRecenter
open SplitSubmersionLevelSet EquivariantExcisionGraph ZeroSetCircleExcision
open RecenterSolutionQuotient
open IndexTheory.Donaldson
open ComplexProjectiveLink (UnitSphere CircleQuotient)
open IndexTheory.Index.ConeEndBoundary IndexTheory.Index.SmoothHomologicalOrientation
open IndexTheory.Index.RadialGraphCollar IndexTheory.Index.ActualRetainedCollar
open IndexTheory.Index.SpinorFramedBundle IndexTheory.Index.FramedConeEndConsumer
open IndexTheory.Index.OpenEmbeddingLocalOrientation
open IndexTheory.Index.ActualRetainedInteriorEmbedding

private theorem no_oriented_embedding_of_collar_aux (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0)
    (rad : X → ℝ) (r : ℝ) (Fr : Set X) (hcollar : HasProperCollar X K rad r Fr)
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    (n : ℕ) (hn : n = 2 * m + 1) (hE : Module.finrank ℝ E = n)
    (j : C(((OrbitPrincipalFiber.projection '' Fr)ᶜ : Set (QuotientBase (X := X))), Y))
    (hj : IsOpenEmbedding j) (μ : ∀ y : Y, integralLocalHomology n y)
    (hμ : IsLocallyRealizedOrientation n μ) : False := by
  subst hn
  obtain ⟨U, e, h, hl, hUo, he, hcl, hco, hheq, hlheq, hlift, -, hlr, hUc, hUF⟩ := hcollar
  have hU : U = (OrbitPrincipalFiber.projection '' Fr)ᶜ := by rw [← hUF, compl_compl]
  subst hU
  let := spinorFree s hs hne
  let := spinorFiberBundle s hs hne
  have := spinorPrincipal s hs hne
  obtain ⟨hc, ht⟩ := compact_t2_base (X := X)
  obtain ⟨q⟩ := ActualLinkConeEndConsumer.nonempty_link K m hm
  have : Nonempty ((OrbitPrincipalFiber.projection '' Fr)ᶜ : Set (QuotientBase (X := X))) :=
    ⟨e (⟨1 / 2, by norm_num, by norm_num⟩, q)⟩
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (H := E) (M := Y)
  have : LocallyCompactSpace ((OrbitPrincipalFiber.projection '' Fr)ᶜ :
    Set (QuotientBase (X := X))) := hj.locallyCompactSpace
  obtain ⟨μ', hμ'⟩ := isLocallyRealizedOrientation_pullback (2 * m + 1) j hj μ hμ
  let := hj.singletonChartedSpace
  let : ChartedSpace E ((OrbitPrincipalFiber.projection '' Fr)ᶜ : Set (QuotientBase (X := X))) :=
    ChartedSpace.comp E Y _
  exact no_framed_oriented_cone_end K m hm _ hE μ' hμ'.1 hμ'.2 e he hcl hco h hheq hlift

/-- A proper collar on a compact Hausdorff space with a nowhere-vanishing weight-one spinor
forbids every open embedding of the collar interior into a Hausdorff space charted on a
finite-dimensional real space with a locally realized orientation of the chart dimension.
The dimension is forced to be `2m + 1` by invariance of dimension along the collar. -/
theorem no_oriented_embedding_of_collar (K : Type) [NormedAddCommGroup K] [NormedSpace ℂ K]
    [FiniteDimensional ℂ K] (m : ℕ) (hm : Module.finrank ℂ K = m + 1)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction Circle X]
    [ContinuousSMul Circle X]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (s : C(X, V)) (hs : ∀ (z : Circle) x, s (z • x) = (z : ℂ) • s x) (hne : ∀ x, s x ≠ 0)
    (rad : X → ℝ) (r : ℝ) (Fr : Set X) (hcollar : HasProperCollar X K rad r Fr)
    {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    (j : C(((OrbitPrincipalFiber.projection '' Fr)ᶜ : Set (QuotientBase (X := X))), Y))
    (hj : IsOpenEmbedding j) (μ : ∀ y : Y, integralLocalHomology (Module.finrank ℝ E) y)
    (hμ : IsLocallyRealizedOrientation (Module.finrank ℝ E) μ) : False := by
  have hn : Module.finrank ℝ E = 2 * m + 1 := by
    obtain ⟨U, e, h, hl, hUo, he, hcl, hco, hheq, hlheq, hlift, hhr, hlr, hUc, hUF⟩ := hcollar
    have hU : U = (OrbitPrincipalFiber.projection '' Fr)ᶜ := by rw [← hUF, compl_compl]
    subst hU
    obtain ⟨q⟩ := ActualLinkConeEndConsumer.nonempty_link K m hm
    have : T1Space (CircleQuotient K) :=
      (ActualProjectiveLinkHomologyConsumer.linkHomeomorph K m hm).isEmbedding.t1Space
    have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
    let ψ1 : OpenPartialHomeomorph (Ioo (0 : ℝ) 1) ℝ :=
      (isOpen_Ioo (a := (0 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
        Subtype.val
    let ψ2 := (ActualProjectiveLinkHomologyConsumer.linkHomeomorph K m hm).toOpenPartialHomeomorph.trans
      (chartAt (Fin m → ℂ) (ActualProjectiveLinkHomologyConsumer.linkHomeomorph K m hm q))
    have hx : ((⟨1 / 2, by norm_num, by norm_num⟩ : Ioo (0 : ℝ) 1), q) ∈ (ψ1.prod ψ2).source :=
      ⟨mem_univ _, mem_univ _, mem_chart_source (Fin m → ℂ)
        (ActualProjectiveLinkHomologyConsumer.linkHomeomorph K m hm q)⟩
    rw [LocalHomologyDimension.finrank_eq_of_isOpenEmbedding (ψ1.prod ψ2) _ hx (j.comp e)
      (hj.comp he), Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, Complex.finrank_real_complex,
      smul_eq_mul]
    ring
  exact no_oriented_embedding_of_collar_aux K m hm s hs hne rad r Fr hcollar _ hn rfl j hj μ hμ

variable {P E F Z : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F] [CompleteSpace F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

omit [NormedSpace ℝ P] [CompleteSpace P] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [CompleteSpace F] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z] in
/-- Codex's open irreducible locus is Hausdorff when the solution fibre is compact. -/
theorem t2_openLocus (G : P × E → F) (f1 : P × E → Z) (u : E) (η : Z)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ RegularFiberQuotientPatch.equationFiber G f1 η ↔
      x ∈ RegularFiberQuotientPatch.equationFiber G f1 η) :
    T2Space (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)) := by
  let := RegularFiberQuotientChart.physicalAction G f1 u η hs
  have := RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs
  have : CompactSpace (RegularFiberQuotientPatch.equationFiber G f1 η) :=
    isCompact_iff_compactSpace.mp hcompact
  obtain ⟨-, ht⟩ := compact_t2_base (X := RegularFiberQuotientPatch.equationFiber G f1 η)
  have : T2Space (UniversalCircleQuotient4.orbitQuotient
    (RegularFiberQuotientChart.physicalAction G f1 u η hs)) := ht
  infer_instance

/-- **The actual irreducible locus is not a homologically oriented manifold** (of any
dimension; the dimension `2m + 1` is forced by the collar). -/
theorem no_oriented_irreducible_locus
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (m : ℕ) (hm : Module.finrank ℂ (D p).ker = m + 1)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ RegularFiberQuotientPatch.equationFiber G f1 η ↔
      x ∈ RegularFiberQuotientPatch.equationFiber G f1 η)
    (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [ChartedSpace M (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))]
    (μ : ∀ y : IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs),
      integralLocalHomology (Module.finrank ℝ M) y) :
    ¬ IsLocallyRealizedOrientation (Module.finrank ℝ M) μ := by
  intro hμ
  have := t2_openLocus G f1 u η hcompact hs
  obtain ⟨hR, hs0, ε, hε, δ, hδ, hdata⟩ := actual_retained_collar
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hfinite hcompact m hm
  obtain ⟨hR1, hs1, hemb⟩ := actual_retained_interior_embeds
    G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD hcompact
  obtain ⟨hup, ⟨hcont, hcU, ht2, s, hs_eq, hs_ne⟩, hcollar⟩ :=
    hdata (ε / 2) (half_pos hε) (half_lt_self hε)
  obtain ⟨hup1, j, hj, hjL, hjeq⟩ := hemb δ (ε / 2) hδ (half_pos hε)
  let j' : C(_, IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs)) :=
    ⟨fun q => ⟨j q, hjL ⟨q, rfl⟩⟩, j.continuous.subtype_mk _⟩
  have hj' : IsOpenEmbedding j' := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap j'.continuous
      (fun a b h => hj.injective (congrArg Subtype.val h)) (fun V hV => ?_)
    have himg : j' '' V = Subtype.val ⁻¹' (j '' V) := by
      ext w
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, hv, rfl⟩
      · rintro ⟨v, hv, hvw⟩
        exact ⟨v, hv, Subtype.ext hvw⟩
    rw [himg]
    exact (hj.isOpenMap V hV).preimage continuous_subtype_val
  have := hfinite
  let := originalSolutionAction G f1 u η hs0
  let upstairs := solutionHomeomorph G f1 p u η '' LocalGraphExcision.exterior
    (equation G f1 p u η) (kernelProjection (fderiv ℝ (equation G f1 p u η) 0)
      (rightInverse (D p) hD T3) hR) δ (ε / 2)
  let := CompactCircleSolutionQuotient.invariantSetAction upstairs (fun z x => z • x)
    (fun x => one_smul Circle x) (fun z t x => mul_smul z t x) hup
  exact no_oriented_embedding_of_collar (D p).ker m hm s hs_eq hs_ne _ (ε / 2) _ hcollar
    j' hj' μ hμ

/-- **The actual irreducible locus is not a smoothly oriented manifold** of any dimension. -/
theorem no_smoothly_oriented_irreducible_locus
    (G : P × E → F) (f1 : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G=fun x => D x.1 (u+x.2))
    (hf1 : f1=fun x => B (u+x.2) (u+x.2)-(c+L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w=B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v)=B v v)
    (T3 : Z →L[ℝ] P)
    (hr : L.comp T3=ContinuousLinearMap.id ℝ Z)
    (hl : T3.comp L=ContinuousLinearMap.id ℝ P)
    (p : P) (η : Z) (hη : -(c+L p)=η) (hD : Function.Surjective (D p))
    (hfinite : FiniteDimensional ℂ (D p).ker)
    (hcompact : IsCompact {x | G x=0 ∧ f1 x=η})
    (m : ℕ) (hm : Module.finrank ℂ (D p).ker = m + 1)
    (hs : ∀ z x, UniversalCircle4.shiftCircle u z x ∈ RegularFiberQuotientPatch.equationFiber G f1 η ↔
      x ∈ RegularFiberQuotientPatch.equationFiber G f1 η)
    (M : Type) [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    [ChartedSpace M (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))]
    [IsManifold 𝓘(ℝ, M) 1 (IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs))]
    (o : ∀ y : IrreducibleQuotientManifold.openLocus (u := u)
      (RegularFiberQuotientChart.physicalAction G f1 u η hs)
      (RegularFiberQuotientChart.physicalAction_continuous G f1 u η hs),
      Orientation ℝ (TangentSpace 𝓘(ℝ, M) y) (Fin (Module.finrank ℝ M))) :
    ¬ IsLocallyConstantOrientation o := by
  intro ho
  have := t2_openLocus G f1 u η hcompact hs
  obtain ⟨μ, hμ, hloc⟩ := exists_homological_orientation o ho
  exact no_oriented_irreducible_locus G f1 D L B c u hG hf1 hg hB hinv T3 hr hl p η hη hD
    hfinite hcompact m hm hs M μ ⟨hμ, hloc⟩

end IndexTheory.Index.ActualIrreducibleLocusObstruction
#lint- only unusedArguments simpNF checkType synTaut
