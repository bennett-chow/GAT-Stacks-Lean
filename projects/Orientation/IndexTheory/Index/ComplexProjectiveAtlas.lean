import IndexTheory.Index.ComplexProjectiveFundamentalClass
import IndexTheory.Index.HopfHyperplane
import DifferentialGeometry.Topology.Homology.ManifoldCapDuality
import Mathlib.Tactic.Linter

/-!
# Topological atlas and Poincaré duality for complex projective space

For a complex vector space `E` of dimension `m + 1`, each nonzero functional `ℓ` gives the
actual affine chart `ℙ(E) ⊇ {ℓ ≠ 0} ≃ₜ ker ℓ ≃ ℂ^m`. These charts make `ℙ(E)` a
topological charted space modelled on `ℂ^m`. Together with the fundamental class of
`CP m` (a local generator at every point), the pinned topological cap-duality theorem
gives Poincaré duality on `CP (j+1)`: capping with the fundamental class is a bijection
`H²(CP (j+1)) ≃ H_{2j}(CP (j+1))`, so `H²(CP (j+1))` is infinite cyclic.

No smooth structure, orientation or Hopf-class identification is asserted.
-/
noncomputable section
set_option autoImplicit false
namespace IndexTheory.Index.ComplexProjectiveAtlas
open Set Topology DifferentialGeometry.Topology
open IndexTheory.Donaldson IndexTheory.Donaldson.ComplexHopfAtlas IndexTheory.Index.HopfHyperplane
open IndexTheory.Index.ComplexProjectiveHomology IndexTheory.Index.ComplexProjectiveFundamentalClass

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

omit [FiniteDimensional ℂ E] in
theorem ne_zero_of_mem_chartDomain {ell : E →L[ℂ] ℂ} {p : Projectivization ℂ E}
    (hp : p ∈ chartDomain ell) : ell ≠ 0 := by
  rintro rfl
  exact hp (by simp)

theorem finrank_ker {ell : E →L[ℂ] ℂ} (hell : ell ≠ 0) (m : ℕ)
    (hm : Module.finrank ℂ E = m + 1) : Module.finrank ℂ ell.ker = m := by
  have hsurj : Function.Surjective ell := by
    obtain ⟨u, hu⟩ := exists_coordinate_one ell hell
    intro z
    exact ⟨z • u, by simp [hu]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (ell : E →ₗ[ℂ] ℂ)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hm] at h
  change Module.finrank ℂ (LinearMap.ker (ell : E →ₗ[ℂ] ℂ)) = m
  omega

/-- The inverse affine chart, from the model `ℂ^m` onto the open chart domain. -/
def chartEmbedding {m : ℕ} (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1)
    (e : ell.ker ≃L[ℂ] (Fin m → ℂ)) (w : Fin m → ℂ) : Projectivization ℂ E :=
  ((affineComplementHomeomorph ell u hu).symm (e.symm w) : Projectivization ℂ E)

omit [FiniteDimensional ℂ E] in
theorem isOpenEmbedding_chartEmbedding {m : ℕ} (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1)
    (e : ell.ker ≃L[ℂ] (Fin m → ℂ)) : IsOpenEmbedding (chartEmbedding ell u hu e) :=
  (isOpen_chartDomain ell).isOpenEmbedding_subtypeVal.comp
    ((affineComplementHomeomorph ell u hu).symm.isOpenEmbedding.comp
      e.symm.toHomeomorph.isOpenEmbedding)

omit [FiniteDimensional ℂ E] in
theorem range_chartEmbedding {m : ℕ} (ell : E →L[ℂ] ℂ) (u : E) (hu : ell u = 1)
    (e : ell.ker ≃L[ℂ] (Fin m → ℂ)) : range (chartEmbedding ell u hu e) = chartDomain ell := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact ((affineComplementHomeomorph ell u hu).symm (e.symm w)).property
  · intro hp
    refine ⟨e (affineComplementHomeomorph ell u hu ⟨p, hp⟩), ?_⟩
    simp [chartEmbedding]

/-- The selected affine chart at a point, for `dim_ℂ E = m + 1`. -/
def chartAtPoint (m : ℕ) (hm : Module.finrank ℂ E = m + 1) (p : Projectivization ℂ E) :
    OpenPartialHomeomorph (Projectivization ℂ E) (Fin m → ℂ) :=
  let ell := Classical.choose (exists_chartDomain p)
  have hp : p ∈ chartDomain ell := Classical.choose_spec (exists_chartDomain p)
  have hell : ell ≠ 0 := ne_zero_of_mem_chartDomain hp
  let u := Classical.choose (exists_coordinate_one ell hell)
  have hu : ell u = 1 := Classical.choose_spec (exists_coordinate_one ell hell)
  let e : ell.ker ≃L[ℂ] (Fin m → ℂ) := ContinuousLinearEquiv.ofFinrankEq
    (by rw [finrank_ker hell m hm, Module.finrank_fin_fun])
  ((isOpenEmbedding_chartEmbedding ell u hu e).toOpenPartialHomeomorph _).symm

theorem mem_chartAtPoint_source (m : ℕ) (hm : Module.finrank ℂ E = m + 1)
    (p : Projectivization ℂ E) : p ∈ (chartAtPoint m hm p).source := by
  simp only [chartAtPoint, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]
  rw [range_chartEmbedding]
  exact Classical.choose_spec (exists_chartDomain p)

/-- Complex projective space is a topological charted space modelled on `ℂ^m`. -/
@[reducible] def chartedSpace (m : ℕ) (hm : Module.finrank ℂ E = m + 1) :
    ChartedSpace (Fin m → ℂ) (Projectivization ℂ E) where
  atlas := range (chartAtPoint m hm)
  chartAt := chartAtPoint m hm
  mem_chart_source := mem_chartAtPoint_source m hm
  chart_mem_atlas p := ⟨p, rfl⟩

instance chartedSpaceCP (m : ℕ) : ChartedSpace (Fin m → ℂ) (CP m) :=
  chartedSpace m (Module.finrank_fin_fun ℂ)

instance compactSpaceCP (m : ℕ) : CompactSpace (CP m) :=
  ComplexProjectiveLink.compactSpace_projectivization

theorem finrank_model (j : ℕ) : Module.finrank ℝ (Fin (j + 1) → ℂ) = 2 + 2 * j := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Complex.finrank_real_complex, smul_eq_mul]
  ring

private theorem isLocalGenerator_cast {X : Type} [TopologicalSpace X] {n n' : ℕ} (h : n = n')
    (c : integralSingularHomology n X) (hc : ∀ y, IsLocalGenerator n c y) (y : X) :
    IsLocalGenerator n'
      ((CategoryTheory.eqToHom (congrArg (fun k => integralSingularHomology k X) h)).hom c) y := by
  subst h
  exact hc y

/-- Poincaré duality on `CP (j+1)`: capping with a fundamental class is a bijection from
`H²` onto `H_{2j}`. -/
theorem capStepTwo_bijective (j : ℕ) {c : integralSingularHomology (2 * (j + 1)) (CP (j + 1))}
    (hc : ∀ y, IsLocalGenerator (2 * (j + 1)) c y) :
    Function.Bijective (fun α : IntegralH2 (CP (j + 1)) => capStepTwo j α c) := by
  have h : 2 * (j + 1) = 2 + 2 * j := by ring
  exact integralSingularCohomologyCapProduct_bijective_of_chartedSpace_of_local_generators
    (E := Fin (j + 1) → ℂ) (X := CP (j + 1)) 2 (2 * j) (finrank_model j).symm _
    (isLocalGenerator_cast h c hc)

/-- `H²(CP (j+1))` is infinite cyclic. -/
theorem exists_generator_H2 (j : ℕ) :
    ∃ x : IntegralH2 (CP (j + 1)), Function.Bijective (fun z : ℤ => z • x) := by
  obtain ⟨c, hcgen, hcloc⟩ := exists_fundamentalClass_CP (j + 1)
  obtain ⟨g, hg⟩ := (homology_CP j).2
  have hι := hyperplaneEmbedding_bijective j (2 * j) le_rfl
  have hf := capStepTwo_bijective j hcloc
  obtain ⟨x, hx⟩ := hf.2 (integralSingularHomologyMap (2 * j) (hyperplaneEmbedding j) g)
  refine ⟨x, ?_⟩
  have hcomp : (fun α : IntegralH2 (CP (j + 1)) => capStepTwo j α c) ∘ (fun z : ℤ => z • x) =
      (integralSingularHomologyMap (2 * j) (hyperplaneEmbedding j)) ∘ (fun z : ℤ => z • g) := by
    funext z
    simp only [Function.comp_apply, capStepTwo_smul, map_zsmul]
    simp only at hx
    rw [hx]
  have hb : Function.Bijective ((fun α : IntegralH2 (CP (j + 1)) => capStepTwo j α c) ∘
      (fun z : ℤ => z • x)) := by
    rw [hcomp]
    exact hι.comp hg
  exact (Function.Bijective.of_comp_iff' hf _).mp hb

end IndexTheory.Index.ComplexProjectiveAtlas
#lint- only unusedArguments simpNF checkType synTaut
