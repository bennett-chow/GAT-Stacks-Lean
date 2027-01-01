/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowSpacetimeCore

/-! # The slice core from the glued space-time maps

Bamler II, arXiv v2 `synthflow31-arxiv-2.tex`, `Thm_smooth_convergence` (Theorem 9.31).

* `LimitRowSpacetimeMaps.sliceConvergence`: the slice at a time `s` of the glued maps, read
  through a regular chart whose slice lies in `ℛ*`, is a `SliceConvergence` (no children);
* `LimitRowSpacetimeMassCaptureStatement E`: the mass-capture child (`ν^∞_t(K) ≤
  ν^k(ψ_k(K)) + ε` for compact `K ⊆ ℛ*_t`), from the fields of the glued maps;
* `limitRowSliceAlong_of_spacetime`: `LimitRowSliceAlongStatement E` from the draft space-time
  core `LimitRowSpacetimeAlongStatement E` and the mass-capture child.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : MeasurableSpace X.M := borel _
private local instance {Y : ℝ} (X : LimitRow.{u} E Y) : BorelSpace X.M := ⟨rfl⟩

namespace LimitRowSpacetimeMaps

variable [NeZero (Module.finrank ℝ E)] {Y : ℝ} {Z : ℕ → LimitRow.{u} E Y} {φ : ℕ → ℕ}
  {R : MetricFlowPair.{u} (Iic (0 : ℝ))}
  {C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow) (Iic (0 : ℝ))}
  {M : ℕ} {a : ℝ} {hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected}
  {hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial}
  {hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a)}

omit [FiniteDimensional ℝ E] in
/-- The chart slice `y ↦ c(y, s)` is continuous into space-time. -/
theorem continuous_chartSlice (c : R.flow.RegularChart) {s : ℝ} (hs : s ∈ c.times) :
    Continuous fun y : c.Carrier => c.toSpaceTime (y, ⟨s, hs⟩) :=
  c.isOpenEmbedding_toSpaceTime.continuous.comp (continuous_id.prodMk continuous_const)

/-- **The slice of the glued maps in a chart whose slice lies in `ℛ*`** is a
`SliceConvergence` with charts `y ↦ ψ_k(c(y, s))`. -/
def sliceConvergence (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times)
    (hpts : ∀ y : c.Carrier, c.toSpaceTime (y, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat) :
    SliceConvergence Z φ s (c.metric s) where
  domain i := {y | c.toSpaceTime (y, ⟨s, hs⟩) ∈ D.domain i}
  domain_open i := (D.domain_open i).preimage (continuous_chartSlice c hs)
  exhausts K hK := by
    filter_upwards [D.exhausts _ (hK.image (continuous_chartSlice c hs))
      (by rintro _ ⟨y, -, rfl⟩; exact hpts y)] with i hi y hy
    exact hi ⟨y, hy, rfl⟩
  chart i y := D.map i (c.toSpaceTime (y, ⟨s, hs⟩))
  chart_smooth i := D.slice_smooth c i s hs
  chart_injOn i y hy y' hy' h :=
    congrArg Prod.fst (c.injective_toSpaceTime (D.injOn i _ hy _ hy' rfl h))
  metric_converges c' hc' K hKt hK p :=
    D.slice_metric c s hs c' hc' K hKt hK (fun _ _ => hpts _) p
  radius_lower K hK := by
    obtain ⟨r, hr, hk⟩ := D.radius_lower _ (hK.image (continuous_chartSlice c hs))
      (by rintro _ ⟨y, -, rfl⟩; exact hpts y)
    refine ⟨r, hr, ?_⟩
    filter_upwards [hk] with i hi z hz
    exact hi _ ⟨z, hz, rfl⟩
  density_lower K hK := by
    obtain ⟨η, hη, c₀, hc₀, hk⟩ := D.density_lower _ (hK.image (continuous_chartSlice c hs))
      (by rintro _ ⟨y, -, rfl⟩; exact hpts y)
    refine ⟨η, hη, c₀, hc₀, ?_⟩
    filter_upwards [hk] with i hi σ hσ z hz
    exact hi σ hσ _ ⟨z, hz, rfl⟩

theorem sliceConvergence_chart (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat)
    (c : R.flow.RegularChart) (s : ℝ) (hs : s ∈ c.times)
    (hpts : ∀ y : c.Carrier, c.toSpaceTime (y, ⟨s, hs⟩) ∈ limitRowStar Z φ R C M a hI hIn hcompat)
    (k : ℕ) (y : c.Carrier) :
    (D.sliceConvergence c s hs hpts).chart k y = D.map k (c.toSpaceTime (y, ⟨s, hs⟩)) :=
  rfl

end LimitRowSpacetimeMaps

variable (E) in
/-- **Child (mass capture, Theorem 9.31(a), density line, integrated).** For the glued maps of
`LimitRowSpacetimeMaps`, a window time `t` and a compact `K ⊆ ℛ*_t`, for every `ε > 0`,
eventually `ν^∞_t(K) ≤ ν^k_{T_k + t}(ψ_k(K)) + ε`.

*Why true.* Eventually `K ⊆ U_k` (`exhausts`), where `ψ_k` is injective (`injOn`); `K ⊆ ℛ` is
covered by finitely many chart slices at relatively interior times (`star_subset_regular`), on
which `dν^∞_t = v^∞ dg^∞_t` (`density_eq`). By `slice_metric` the slice of `ψ_k` is an
immersion with `ψ_k^* g_k → g^∞_t` uniformly on `K`, so by the change of variables formula
`ν^k(ψ_k(K)) = ∫_K (v_k ∘ ψ_k) d(ψ_k^* g_k)`, which tends to `∫_K v^∞ dg^∞_t = ν^∞_t(K)` by
`density_tendsto` (here `t < 0`, so the row measure has density `v_k`). Measure-theoretic and
implementational. -/
def LimitRowSpacetimeMassCaptureStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], ∀ (Y : ℝ) (Z : ℕ → LimitRow.{u} E Y) (φ : ℕ → ℕ)
    (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))) (M : ℕ) (a : ℝ)
    (hI : ∀ o, (limitRowWindow Z φ R M a o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M a o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M a))
    (D : LimitRowSpacetimeMaps Z φ R C M a hI hIn hcompat) (t : R.times)
    (K : Set (R.flow.Slice t)), IsCompact K →
    (∀ y ∈ K, (⟨t, y⟩ : R.flow.SpaceTime) ∈ limitRowStar Z φ R C M a hI hIn hcompat) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      (R.conjugate.probability t : Measure (R.flow.Slice t)) K ≤
        conjugateKernelMeasure (Z (φ k)).S.base.metric (Z (φ k)).K (Z (φ k)).T
          (Z (φ k)).p ((Z (φ k)).T + t) ((fun y => D.map k ⟨t, y⟩) '' K) + ENNReal.ofReal ε

/-- **`LimitRowSliceAlongStatement E` from the draft space-time core and the mass-capture
child**: `χ_k y = ψ_k(t, y)`; clause (A) is `LimitRowSpacetimeMaps.sliceConvergence`, the radius
floor of (B) is `radius_lower` on the image of `K` in space-time. -/
theorem limitRowSliceAlong_of_spacetime (hcore : LimitRowSpacetimeAlongStatement.{u} E)
    (hmass : LimitRowSpacetimeMassCaptureStatement.{u} E) :
    LimitRowSliceAlongStatement.{u} E := by
  intro _ Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat t htw
  obtain ⟨D⟩ := hcore Y Z hlim φ R C hZ a M hlt hS hI hIn hcompat
  refine ⟨fun k y => D.map k ⟨t, y⟩, fun c hs hpts => ?_, fun K hK hKs => ?_⟩
  · have hpts' : ∀ y : c.Carrier, c.toSpaceTime (y, ⟨t, hs⟩) ∈
        limitRowStar Z φ R C M a hI hIn hcompat := fun y => ⟨htw, hpts y⟩
    refine ⟨fun ⟨y⟩ => D.dim_eq c (y, ⟨t, hs⟩) (hpts' y),
      D.sliceConvergence c t hs hpts', fun k y => rfl⟩
  · have hR : R.times = Iic 0 := hZ.2.1
    have hacc : IsLeftAccumulationTime R.times t := by
      intro ε hε
      have hiff : ∀ r : ℝ, r ∈ R.times ↔ r ≤ 0 := fun r => by rw [hR]; rfl
      have h0 : (t : ℝ) ≤ 0 := (hiff t).1 t.2
      have hmem : (t : ℝ) - ε / 2 ∈ R.times := (hiff _).2 (by linarith)
      exact ⟨(t : ℝ) - ε / 2, hmem, by linarith, by linarith⟩
    have hcont := R.flow.continuous_sliceInclusion t hacc
    have hKst : (fun y : R.flow.Slice t => (⟨t, y⟩ : R.flow.SpaceTime)) '' K ⊆
        limitRowStar Z φ R C M a hI hIn hcompat := by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨htw, hKs y hy⟩
    obtain ⟨r, hr, hk⟩ := D.radius_lower _ (hK.image hcont) hKst
    refine ⟨r, hr, ?_, fun ε hε =>
      hmass Y Z φ R C M a hI hIn hcompat D t K hK (fun y hy => ⟨htw, hKs y hy⟩) ε hε⟩
    filter_upwards [hk] with k hk' y hy
    exact hk' _ ⟨y, hy, rfl⟩

end RicciFlow.Bamler.Structure
