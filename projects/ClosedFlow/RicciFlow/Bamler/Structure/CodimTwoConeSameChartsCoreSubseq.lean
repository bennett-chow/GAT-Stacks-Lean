/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue

/-! **OFF-ROUTE for Prop 16.1 (Lane C, 2026-11-30).** The same-chart transfers (Coord, Radial,
Metric, Exhaustion), their fills and `CodimTwoRegularChartStaticExtendUniformStatementGen` are
not on the Prop 16.1 route: `hConeLimG` is proved at a single age
(`codimTwoConeSliceLimitGen`, `Prop161Proved.lean`, via `codimTwoConeSliceLimitGen_of_singleAge`),
which needs no every-age family and no age propagation. Kept for reference; not deleted. -/

/-! # Glued space-time maps along a further subsequence

Bamler II, Theorem 9.31 (`Thm_smooth_convergence`): every field of the glued maps
`LimitRowSpacetimeMapsAlong' … κ` is of "eventually" or "converges" type, so the maps restrict
to any further subsequence `κ ∘ μ`.

* `LimitRowSpacetimeMapsAlong'.subseq`: the restriction;
* `exists_subseq_forall_of_finite`: finitely many subsequence properties, each obtainable along
  a further subsequence of any subsequence carrying a stable datum and each stable under further
  subsequences, hold simultaneously along one further subsequence.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure


variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

namespace LimitRowSpacetimeMapsAlong'

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)} {κ : ℕ → ℕ}

/-- **Glued maps along a further subsequence.** Glued maps along `κ` restrict to glued maps
along `κ ∘ μ` for every strictly increasing `μ`. -/
def subseq (D : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat κ) {μ : ℕ → ℕ}
    (hμ : StrictMono μ) : LimitRowSpacetimeMapsAlong' Z φ R C M a hI hIn hcompat (κ ∘ μ) where
  domain k := D.domain (μ k)
  map k := D.map (μ k)
  densityLimit := D.densityLimit
  domain_open k := D.domain_open (μ k)
  domain_mono _ _ h := D.domain_mono (hμ.monotone h)
  domain_subset k := D.domain_subset (μ k)
  exhausts K hK hKs := hμ.tendsto_atTop.eventually (D.exhausts K hK hKs)
  injOn k := D.injOn (μ k)
  star_subset_regular := D.star_subset_regular
  dim_eq := D.dim_eq
  slice_smooth c k := D.slice_smooth c (μ k)
  slice_metric c s hs c' hc' K hKt hK hKs p :=
    (D.slice_metric c s hs c' hc' K hKt hK hKs p).comp_subseq hμ
  joint_smooth c k := D.joint_smooth c (μ k)
  joint_metric c c' hc' := (D.joint_metric c c' hc').comp_subseq hμ
  time_vector c c' hc' := (D.time_vector c c' hc').comp_subseq hμ
  radius_lower K hK hKs := by
    obtain ⟨r, hr, hev⟩ := D.radius_lower K hK hKs
    exact ⟨r, hr, hμ.tendsto_atTop.eventually hev⟩
  density_lower K hK hKs := by
    obtain ⟨η, hη, c, hc, hev⟩ := D.density_lower K hK hKs
    exact ⟨η, hη, c, hc, hμ.tendsto_atTop.eventually hev⟩
  density_tendsto K hK hKs ε hε := hμ.tendsto_atTop.eventually (D.density_tendsto K hK hKs ε hε)
  density_joint c c' hc' := (D.density_joint c c' hc').comp_subseq hμ
  density_eq := D.density_eq
  kernel_pairs K hK hKs ε hε := hμ.tendsto_atTop.eventually (D.kernel_pairs K hK hKs ε hε)

end LimitRowSpacetimeMapsAlong'

/-- **One further subsequence for finitely many properties.** Let `Q κ` be a datum stable under
further subsequences, and `P j κ` properties of subsequences, each stable under further
subsequences, such that for every `j` and every `κ` carrying `Q`, `P j` holds along a further
subsequence of `κ`. Then for every `κ` carrying `Q` all `P j` hold along one further
subsequence. -/
theorem exists_subseq_forall_of_finite {ι : Type*} [Finite ι] (Q : (ℕ → ℕ) → Prop)
    (P : ι → (ℕ → ℕ) → Prop)
    (hQ : ∀ κ μ, StrictMono μ → Q κ → Q (κ ∘ μ))
    (hP : ∀ j κ μ, StrictMono μ → P j κ → P j (κ ∘ μ))
    (h : ∀ j κ, StrictMono κ → Q κ → ∃ μ, StrictMono μ ∧ P j (κ ∘ μ))
    (κ : ℕ → ℕ) (hκ : StrictMono κ) (hQκ : Q κ) :
    ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ j, P j (κ ∘ μ) := by
  classical
  have := Fintype.ofFinite ι
  suffices hs : ∀ s : Finset ι, ∃ μ : ℕ → ℕ, StrictMono μ ∧ ∀ j ∈ s, P j (κ ∘ μ) by
    obtain ⟨μ, hμ, hall⟩ := hs Finset.univ
    exact ⟨μ, hμ, fun j => hall j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert j t _ ih =>
    obtain ⟨μ, hμ, hall⟩ := ih
    obtain ⟨μ', hμ', hj⟩ := h j (κ ∘ μ) (hκ.comp hμ) (hQ κ μ hμ hQκ)
    refine ⟨μ ∘ μ', hμ.comp hμ', fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hj
    · exact hP i (κ ∘ μ) μ' hμ' (hall i hi)

end RicciFlow.Bamler.Structure
