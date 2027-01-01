import IndexTheory.DeRham.SmoothRelativeHomology

/-!
# Actual relative smooth cochain restrictions

Package the existing relative cochain pullback as a map of the same cochain
complexes. Its induced cohomology map is proved to be the existing public
relative pullback, keeping the Mayer–Vietoris interface on the actual carriers.
-/
noncomputable section
open CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeCochainRestriction
open IndexTheory.DeRham
universe u v w
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type w} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type w} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type u} [TopologicalSpace N] [ChartedSpace G N]

/-- The actual pullback as a map of the existing relative cochain complexes. -/
def relativeCochainHom (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) :
    relCochainComplex J N B ⟶ relCochainComplex I M A where
  f k := ModuleCat.ofHom (relCochainPullback f hf hAB k)
  comm' := by
    intro i j hij
    have hj : i + 1 = j := hij
    subst j
    rw [relCochainComplex_d, relCochainComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact relCoboundary_relCochainPullback f hf hAB i c

/-- Induced cohomology retains the same actual relative pullback. -/
theorem homologyMap_relativeCochainHom (f : M → N) (hf : ContMDiff I J ∞ f)
    {A : Set M} {B : Set N} (hAB : Set.MapsTo f A B) (n : ℕ) :
    (HomologicalComplex.homologyMap (relativeCochainHom f hf hAB) n).hom =
      relCohomologyMap f hf hAB n := by
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := relCocycleClass_surjective B n a
  rw [relCohomologyMap_relCocycleClass]
  let φ := relativeCochainHom f hf hAB
  apply (ModuleCat.mono_iff_injective ((relCochainComplex I M A).homologyι n)).mp inferInstance
  have h1 := congrArg (fun k => k (relCocycleClass B n z))
    (HomologicalComplex.homologyι_naturality φ n)
  have h2 := congrArg (fun k => k z.val) (HomologicalComplex.p_opcyclesMap φ n)
  change (relCochainComplex I M A).homologyι n (HomologicalComplex.homologyMap φ n
    (cocomplexCycleClass (relCochainComplex J N B) n z)) =
    (relCochainComplex I M A).homologyι n
      (cocomplexCycleClass (relCochainComplex I M A) n (relCocyclesPullback f hf hAB n z))
  have hz := cocomplexCycleClass_homologyι (relCochainComplex J N B) n z
  have hz' := cocomplexCycleClass_homologyι (relCochainComplex I M A) n
    (relCocyclesPullback f hf hAB n z)
  exact (h1.trans ((congrArg (HomologicalComplex.opcyclesMap φ n) hz).trans h2)).trans hz'.symm

end IndexTheory.SpinCIndex.RelativeCochainRestriction
