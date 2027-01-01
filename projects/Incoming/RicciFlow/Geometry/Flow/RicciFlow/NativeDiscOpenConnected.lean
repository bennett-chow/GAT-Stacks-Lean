/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscEndControl

/-! # Preconnected complements by complex lines -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

/-- A nonempty subset of a preconnected space is dense and
preconnected if locally it is a union of holomorphic nonzero loci.
No connectedness of the fibers of a morphism occurs here. -/
def nativeDiscOpenConnectedContract : Prop :=
  ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (S : Set Y), S.Nonempty →
    (∀ p : Y, ∃ (c : OpenPartialHomeomorph Y F) (U : Set F),
      p ∈ c.source ∧ IsOpen U ∧ U ⊆ c.target ∧ c p ∈ U ∧
      ∀ z ∈ U, c.symm z ∈ S → ∃ f : F → ℂ, f z ≠ 0 ∧
        ∀ w ∈ U, DifferentiableAt ℂ f w ∧ (f w ≠ 0 → c.symm w ∈ S)) →
    Dense S ∧ IsPreconnected S

open Metric
open private punctured_complex from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscPuncturedBox

private lemma line_nonzero {D : Set ℂ} (ho : IsOpen D) (hp : IsPreconnected D)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f D) (h0 : (0 : ℂ) ∈ D) (hn : f 0 ≠ 0) :
    let S := {z ∈ D | f z ≠ 0}
    D ⊆ closure S ∧ IsPreconnected S := by
  intro S
  have hd (z) (hz : z ∈ D) : ∀ᶠ w in 𝓝[≠] z, w ∈ S := by
    have he : ∀ᶠ w in 𝓝[≠] z, f w ≠ 0 := by
      by_contra! h
      exact hn (hf.eqOn_zero_of_preconnected_of_frequently_eq_zero hp hz h h0)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz), he] with w hw hw'
    exact ⟨hw, hw'⟩
  have hcl : D ⊆ closure S := fun z hz =>
    mem_closure_iff_frequently.mpr ((hd z hz).frequently.filter_mono nhdsWithin_le_nhds)
  refine ⟨hcl, ?_⟩
  intro A B ha hb hab hsa hsb
  have hc : D ⊆ closure (S ∩ A) ∪ closure (S ∩ B) := by
    rw [← closure_union, ← inter_union_distrib_left, inter_eq_self_of_subset_left hab]
    exact hcl
  obtain ⟨z, hz, za, zb⟩ := isPreconnected_closed_iff.mp hp _ _ isClosed_closure
    isClosed_closure hc ⟨hsa.choose, hsa.choose_spec.1.1, subset_closure hsa.choose_spec⟩
      ⟨hsb.choose, hsb.choose_spec.1.1, subset_closure hsb.choose_spec⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hd z hz))
  let U := (fun u : ℂ => u + z) '' (ball 0 r \ {0})
  have hU : IsPreconnected U := (punctured_complex r hr).image _
    (continuous_id.add continuous_const).continuousOn
  have he (w) : w ∈ U ↔ dist w z < r ∧ w ≠ z := by
    constructor
    · rintro ⟨u, ⟨hu, hn'⟩, rfl⟩
      simpa [mem_ball, dist_eq_norm, Set.mem_singleton_iff] using And.intro hu hn'
    rintro ⟨hw, hw'⟩
    exact ⟨w - z, ⟨by simpa [mem_ball, dist_eq_norm] using hw,
      show w - z ≠ 0 from sub_ne_zero.mpr hw'⟩, sub_add_cancel w z⟩
  have hus : U ⊆ S := fun w hw => hball ((he w).mp hw).1 ((he w).mp hw).2
  have ht (A' : Set ℂ) (hA : IsOpen A') (hz' : z ∈ closure (S ∩ A')) :
      (U ∩ A').Nonempty := by
    have hn' : ∀ᶠ w in 𝓝[≠] z, w ∈ U := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (ball_mem_nhds z hr)] with w hw hw'
      exact (he w).mpr ⟨hw', hw⟩
    obtain ⟨w, ⟨_, hw⟩, hw'⟩ :=
      ((mem_closure_iff_frequently.mp hz').and_eventually (ball_mem_nhds z hr)).exists
    by_cases hwz : w = z
    · subst w
      exact (hn'.and (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hw))).exists
    exact ⟨w, (he w).mpr ⟨hw', hwz⟩, hw⟩
  obtain ⟨w, hw, hw'⟩ := hU A B ha hb (hus.trans hab) (ht A ha za) (ht B hb zb)
  exact ⟨w, hus hw, hw'⟩

private lemma chart_join {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {Y : Type*} [TopologicalSpace Y] {S : Set Y} (c : OpenPartialHomeomorph Y F)
    {U : Set F} (ho : IsOpen U) (hc : Convex ℝ U) (ht : U ⊆ c.target)
    {x y : F} (hx : x ∈ U) (hy : y ∈ U) {f : F → ℂ} (hn : f x ≠ 0)
    (hf : ∀ z ∈ U, DifferentiableAt ℂ f z ∧ (f z ≠ 0 → c.symm z ∈ S)) :
    ∃ V : Set Y, V ⊆ S ∧ IsPreconnected V ∧ c.symm x ∈ V ∧ c.symm y ∈ closure V := by
  let L := fun t : ℂ => t • (y - x) + x
  have hl : Differentiable ℂ L := by unfold L; fun_prop
  have h0 : L 0 = x := by simp [L]
  have h1 : L 1 = y := by simp [L]
  let D := L ⁻¹' U
  have hd : IsOpen D := ho.preimage hl.continuous
  have hp : Convex ℝ D := by
    intro a ha b hb r s hr hs hrs
    change L (r • a + s • b) ∈ U
    have he : L (r • a + s • b) = r • L a + s • L b := by
      simp only [L, add_smul, smul_assoc, smul_add]
      rw [add_add_add_comm, ← add_smul, hrs, one_smul]
    rw [he]
    exact hc (show L a ∈ U from ha) (show L b ∈ U from hb) hr hs hrs
  have hg : DifferentiableOn ℂ (f ∘ L) D :=
    fun z hz => (((hf _ hz).1).comp z (hl z)).differentiableWithinAt
  have h₀ : (0 : ℂ) ∈ D := show L 0 ∈ U by rwa [h0]
  have h₁ : (1 : ℂ) ∈ D := show L 1 ∈ U by rwa [h1]
  obtain ⟨hcl, hconn⟩ := line_nonzero hd hp.isPreconnected (hg.analyticOnNhd hd) h₀
    (show f (L 0) ≠ 0 by rwa [h0])
  let H := c.symm ∘ L
  have hh (z) (hz : z ∈ D) : ContinuousAt H z :=
    (c.continuousAt_symm (ht hz)).comp hl.continuous.continuousAt
  refine ⟨H '' {z ∈ D | (f ∘ L) z ≠ 0}, ?_,
    hconn.image H (fun z hz => (hh z hz.1).continuousWithinAt), ?_, ?_⟩
  · rintro _ ⟨z, ⟨hz, hne⟩, rfl⟩
    exact (hf _ hz).2 hne
  · exact ⟨0, ⟨h₀, show f (L 0) ≠ 0 by rwa [h0]⟩, congrArg c.symm h0⟩
  have hm := mem_closure_image (hh 1 h₁) (hcl h₁)
  rwa [show H 1 = c.symm y from congrArg c.symm h1] at hm

/-- For any relative separation, the closure of a nonempty side
is open by the complex line argument. It fills the ambient space. -/
theorem native_disc_open_connected : nativeDiscOpenConnectedContract := by
  intro F _ _ Y _ _ S hs h
  have hside (A B : Set Y) (ha : IsOpen A) (hb : IsOpen B) (hcov : S ⊆ A ∪ B)
      (hsa : (S ∩ A).Nonempty) (he : ¬ (S ∩ (A ∩ B)).Nonempty) :
      closure (S ∩ A) = univ := by
    refine IsClopen.eq_univ ⟨isClosed_closure, ?_⟩ (hsa.mono subset_closure)
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    obtain ⟨c, U, hsrc, ho, ht, hu, hf⟩ := h p
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho (c p) hu
    have hnb : c.source ∩ c ⁻¹' ball (c p) r ∈ 𝓝 p :=
      inter_mem (c.open_source.mem_nhds hsrc) ((c.continuousAt hsrc) (ball_mem_nhds _ hr))
    obtain ⟨x, ⟨hxs, hxa⟩, hx, hx'⟩ := ((mem_closure_iff_frequently.mp hp).and_eventually
      hnb).exists
    obtain ⟨f, hn, hf'⟩ := hf (c x) (hsub hx') (by rwa [c.left_inv hx])
    refine mem_of_superset hnb ?_
    rintro y ⟨hy, hy'⟩
    obtain ⟨V, hv, hc, hxv, hyv⟩ := chart_join (S := S) c isOpen_ball
      (convex_ball _ _) (hsub.trans ht) hx' hy' hn (fun z hz => hf' z (hsub hz))
    rw [c.left_inv hx] at hxv
    rw [c.left_inv hy] at hyv
    refine closure_mono (show V ⊆ S ∩ A from fun z hz => ⟨hv hz, ?_⟩) hyv
    by_contra hz'
    obtain ⟨w, hw, hw'⟩ := hc A B ha hb (hv.trans hcov) ⟨x, hxv, hxa⟩
      ⟨z, hz, (hcov (hv hz)).resolve_left hz'⟩
    exact he ⟨w, hv hw, hw'⟩
  constructor
  · have hd := hside univ ∅ isOpen_univ isOpen_empty (by simp) (by simpa using hs) (by simp)
    exact dense_iff_closure_eq.mpr (by simpa using hd)
  intro A B ha hb hcov hsa hsb
  by_contra he
  obtain ⟨z, hzs, hzb⟩ := hsb
  have hz : z ∈ closure (S ∩ A) := by rw [hside A B ha hb hcov hsa he]; trivial
  obtain ⟨w, hw, hw'⟩ := ((mem_closure_iff_frequently.mp hz).and_eventually
    (hb.mem_nhds hzb)).exists
  exact he ⟨w, hw.1, hw.2, hw'⟩

end DifferentialGeometry.PDE.RicciFlow
end
