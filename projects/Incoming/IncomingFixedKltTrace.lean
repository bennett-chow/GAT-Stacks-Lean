/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu incoming application.
-/
import FixedIncoming

/-! # The given scalar, metric and volume at a fixed interpolation

The resolution, discrepancy and atlas reductions follow `incoming_klt_trace`.
Specialize `incoming_marked_opens` before making any affine choice. Identify
the labelling diffeomorphism by its point values and eliminate both pullbacks.
The actual scalar then has the normalized terminal value on the resolution.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open AlgebraicGeometry.ProjectiveComplexPoints MMPCheck.Projective
namespace DifferentialGeometry.PDE.RicciFlow

variable {σ : Type*} {A : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

open Set Filter
open scoped _root_.Topology ContDiff

open _root_.Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential DifferentialGeometry.Integral.Measure
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
open scoped _root_.Manifold
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace

open _root_.MeasureTheory DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

private local instance {E : Type*} [NormedAddCommGroup E] : MeasurableSpace E := borel E
private local instance {E : Type*} [NormedAddCommGroup E] : BorelSpace E := ⟨rfl⟩
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    MeasurableSpace Ω := borel Ω
private local instance {Y : Type*} [TopologicalSpace Y] (Ω : TopologicalSpace.Opens Y) :
    BorelSpace Ω := ⟨rfl⟩

open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian

open DifferentialGeometry.Geometry.Connection

open FCapacityCanonicalApproximation FCapacityReferenceVolumeRicciProof
open DifferentialGeometry.Geometry.VectorField

open scoped BoundedContinuousFunction
open DifferentialGeometry.Geometry

universe uChart uCover uFrame

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "ptsℂ" s:arg => {u : Sℂ ⟶ _ // u ≫ s = 𝟙 _}

open MMPCheck AlgebraicGeometry.AffineComplexCoordinates

open private atlas_patch from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointatlas

namespace FixedIncomingProof

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [TopologicalSpace V] [ChartedSpace E V]
    [IsManifold 𝓘(ℂ, E) ∞ V] [T2Space V] [SigmaCompactSpace V]

private local instance : MeasurableSpace V := borel V
private local instance : BorelSpace V := ⟨rfl⟩

/-- Rewriting the prescribed interpolation changes only the expression
for the background form. All scalar and current data stay fixed. -/
theorem segment {T : ℝ} {A B : Form E V 2} {μ : Measure V}
    {φ : ℝ → C^∞⟮𝓘(ℝ, E), V; ℝ⟯} {g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) V}
    {u : V → ℝ} (h : AffineSolution T A (T⁻¹ • (B - A)) μ φ g u) :
    RegularMeasureSolution T A B μ φ g u := by
  obtain ⟨hs, hb, hg, hv, hi⟩ := h
  refine ⟨hs, hb, ?_, hv, hi⟩
  intro s ht
  have ee : (1 - s / T) • A + (s / T) • B = A + s • (T⁻¹ • (B - A)) := by
    rw [sub_smul, one_smul, smul_smul, div_eq_mul_inv, smul_sub]
    abel
  rw [ee]
  exact hg s ht

end FixedIncomingProof

-- The resolution, metric presentation and two restrictions share dependent data.
set_option maxRecDepth 2048 in
set_option maxHeartbeats 8000000 in
-- Carry the full resolution, metric and label data through the marked application.
/-- The fixed segment gives the unshifted continuous trace, for the
same supplied family that determines the common heat distance. -/
theorem _root_.MMPCheck.incoming_fixed_klt_trace :
    FixedIncoming.{uChart, uCover, uFrame} := by
  unfold FixedIncoming
  intro d r t 𝒢 ℬ 𝒞 M X X' _ _ _
    p₀ π i _ j _ i' _ s' ht hi hj p'
  let := ordinaryTopology (p' ≫ s')
  let := ordinaryTopology (π ≫ s')
  let := ordinaryTopology s'
  let N := ptsℂ s'
  let Y := ptsℂ (p' ≫ s')
  obtain ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, H⟩ :=
    incoming_marked_opens.{uChart} d r t p₀ π i j i' s' ht hi hj
  refine ⟨hM, hX, cm, cy, ty, tx, cx, tn, cn, con, ?_⟩
  intro pts m δ Ω E _ _ _ _ n hn hd sm ho hc z₀
  have : IsProper (baseℂ d) := (native_disc_marking_pointgrading d).2.2.2.2.1
  have : IsProper (baseℂ r) := (native_disc_marking_pointgrading r).2.2.2.2.1
  have : IsProper (π ≫ s') := by rw [← hi]; infer_instance
  have : IsProper (p' ≫ s') := by rw [← hj]; infer_instance
  have : IsProper (p₀ ≫ π ≫ s') := by rw [← Category.assoc]; infer_instance
  have := QuasiCompact.compactSpace_of_compactSpace (π ≫ s')
  have heq : p₀ ≫ π ≫ s' = p' ≫ s' := (Category.assoc p₀ π s').symm
  have res := (smooth_resolution_iff p₀ (p' ≫ s') (π ≫ s') heq ho n hd).mp hc
  obtain ⟨D₀, hD, hz, hr, hparam⟩ :=
    crossing_resolution p₀ (p' ≫ s') (π ≫ s') heq z₀ n hd res
  refine ⟨D₀, hz, ?_⟩
  intro hnX
  let : Fintype δ := exceptionalFintype p₀
  obtain ⟨e, he, hu⟩ := resolution_field res
  refine ⟨e, he, hu, ?_⟩
  let : Algebra ℂ X.functionField :=
    ((X.presheaf.germ ⊤ (genericPoint X) (by simp)).hom.comp (baseSection (π ≫ s'))).toAlgebra
  have hd' : Order.krullDim X = ↑(Module.finrank ℂ E) := by rw [hn]; simpa using hd
  refine ⟨nonzero_rational_top (π ≫ s') _ hd', ?_⟩
  intro α klt vol₀ hvol₀
  obtain ⟨hfin, hdim⟩ := rational_rank (π ≫ s') (n + 2) hd
  have hw : ∃ Q : Module.Basis (Fin (Module.finrank ℂ E)) X.functionField
      (KaehlerDifferential ℂ X.functionField),
      exteriorPower.ιMulti X.functionField (Module.finrank ℂ E) Q = vol₀ := by
    revert hvol₀ vol₀
    rw [hn]
    exact top_frame hdim
  obtain ⟨Q, hQ⟩ := hw
  obtain ⟨KX, KM, hKX, hKM, hα, hcart, hindex⟩ :=
    metric_cycles (π ≫ s') res (fun i => (hz i).1) hnX e he α klt Q
  refine ⟨Q, hQ, KX, KM, hKX, hKM, hα, hcart, ?_⟩
  intro hπ htgt
  obtain ⟨cY, hY, H⟩ := H α D₀ (fun y => hD (m y)) n hn hd z₀ res.distinct hz hr
    (fun x hx => (hparam x hx).2) hα hπ htgt
  obtain ⟨U₀, hu₀, hiso⟩ := hπ
  obtain ⟨G₀, hn₀, _, hπ₀, hp₀, hcp, hx₀⟩ :=
    regular_target p₀ π (π ≫ s') hr res.nonempty U₀ hu₀ hiso
  refine ⟨G₀, hn₀, hπ₀, hp₀, hcp, hx₀, regular_on_target π s' G₀ hx₀, cY, hY, ?_⟩
  obtain ⟨f, aX, hf, hl, HX⟩ := cover_projective_atlas (π ≫ s') i hi
  obtain ⟨f', aY, hf', hl', HY⟩ := cover_projective_atlas s' i' ht
  refine ⟨f, hf, hl, f', hf', hl', ?_⟩
  intro ι η A B₀
  obtain ⟨PX, hpx, hx⟩ := HX A
  obtain ⟨PY, hpy, hy⟩ := HY B₀
  obtain ⟨e', he', H⟩ := H hnX aX PX aY PY hpx hpy
  have eqe := hu e' he'
  subst e'
  intro V
  obtain ⟨op, cV, hV, H⟩ := H
  refine ⟨op, cV, hV, ?_⟩
  intro rV z
  obtain ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, H⟩ := H
  refine ⟨hc, hjet, hs, h₂, hcon, iV, hiV, hfor, ?_⟩
  obtain ⟨compat, hcy, hΩ, hΩm, hprin, AV, BV, hA, hB, f₁, _, hl₁, H⟩ := H
  refine ⟨compat, hcy, hΩ, hΩm, hprin, ?_⟩
  intro inc projV
  have eq := atlas_lines_unique (π ≫ s') i f₁ f hl₁ hl
  subst f₁
  have hinc : Continuous inc := continuous_subtype_val
  have hq : Continuous projV :=
    (ordinary_projective_morphism (π ≫ s') s' π rfl i i' hi ht).comp hinc
  have germs := ambient_pair_germs s' π i i' hi ht aX aY PX PY
    A.atCenter B₀.atCenter hx hy inc hinc
  have ha : ModelsCover A inc AV := by
    refine cover_form A inc hinc ?_ ?_
    · intro x g hg
      exact ambient_holomorphic (π ≫ s') (𝟙 X) i hi f hl rV hc.1 inc
        (fun y => (Category.comp_id (rV y)).symm) hinc hg
    exact ambient_model_germ hA (fun x => (germs x).1)
  have hb : ModelsCover B₀ projV BV := by
    refine cover_form B₀ projV hq ?_ ?_
    · intro x g hg
      exact ambient_holomorphic s' π i' ht f' hl' rV hc.1 projV (fun _ => rfl) hq hg
    exact ambient_model_germ hB (fun x => (germs x).2)
  have hgV : AnalyticGerms E (fun y => (f y).rep) inc :=
    (analytic_germs_iff_immersion (π ≫ s') i hi f hf hl inc).mpr ⟨hinc, hc.2.1⟩
  refine ⟨AV, BV, ha, hb, fun _ h => cover_form_unique hinc h ha,
    fun _ h => cover_form_unique hq h hb, hgV, ?_⟩
  intro Z
  obtain ⟨opZ, cZ, hZ, hsZ, htZ, H⟩ := H
  refine ⟨opZ, cZ, hZ, hsZ, htZ, ?_⟩
  intro rZ incZ
  obtain ⟨hcZ, BZ, hBZ, kZ, hkZ, H⟩ := H
  have hincZ : Continuous incZ := continuous_subtype_val
  have hgZ : AnalyticGerms E (fun y => (f' y).rep) incZ :=
    (analytic_germs_iff_immersion s' i' ht f' hf' hl' incZ).mpr ⟨hincZ, hcZ.2.1⟩
  have hcovZ : ModelsCover B₀ incZ BZ := by
    refine cover_form B₀ incZ hincZ ?_ (ambient_model_germ hBZ ?_)
    · intro x g hg
      exact ambient_holomorphic s' (𝟙 X') i' ht f' hl' rZ hcZ.1 incZ
        (fun y => (Category.comp_id (rZ y)).symm) hincZ hg
    intro y
    filter_upwards [hincZ.continuousAt.eventually (hy (incZ y))] with z hz
    exact hz.2
  refine ⟨hcZ, hgZ, BZ, hcovZ, fun _ h => cover_form_unique hincZ h hcovZ, kZ, hkZ, ?_⟩
  obtain ⟨a, hlab, _, _, _, b, _, _, hab, _, H⟩ :=
    H inc Subtype.val_injective Subtype.range_val hgV
  have beq : b = Diffeomorph.refl 𝓘(ℝ, E) V ∞ := by
    apply Diffeomorph.ext
    intro x
    exact Subtype.ext ((hlab (b x)).symm.trans (congrArg Subtype.val (hab x)))
  subst b
  obtain ⟨_, _, _, _, H⟩ := H
  intro ℓ hℓ vK hlK
  obtain ⟨P, hP, hdsc, hcoeff, hcharts⟩ := hindex ℓ hℓ hlK
  refine ⟨local_equation_cover vK hlK, P, hP, hdsc, hcoeff, ?_⟩
  intro κ U d₀ cover hd₀ hord B
  obtain ⟨ht₀, ep, ho⟩ := hcharts U d₀ cover hd₀ hord
  rw [← ep] at hdsc
  intro h hsm
  let : MeasurableSpace V := borel V
  intro S volume C hC
  obtain ⟨twt, hS⟩ := norm_atlas_data (π ≫ s') f hnX vK U d₀ hd₀ hord h hsm
  obtain ⟨unique, _, _, _, H⟩ :=
    H U d₀ S cover hd₀ ht₀ hS ℓ hℓ KX KM ho hdsc Q hKX hKM B twt C hC
  refine ⟨twt, unique, ?_⟩
  intro μ hμ
  have hslope := analytic_volume_slope (π ≫ s') hnX i hi rV (fun x => x.val.property)
    (fun x => x.property) hd' hc f hf hl U d₀ cover hd₀ ht₀ S twt
    (fun j y hy => (hS j y hy).1) (fun j y hy => (hS j y hy).2)
    ℓ hℓ KX ho Q hKX B C hC μ hμ
  refine ⟨hslope, ?_⟩
  intro T τ hτ χ hsl φ g u sol
  have hsol : RegularMeasureSolution T AV BV μ φ g u :=
    FixedIncomingProof.segment ((ambient_solution_iff (ratio_patches_of_embedding f hf)
      (fun y => (f y).rep_nonzero) hgV (hτ.1.trans hτ.2) hA.1).mp sol)
  refine ⟨hsol, fun _ hs => (regular_measure_iff hs).mp hsol, ?_⟩
  let eV := (Diffeomorph.refl 𝓘(ℝ, E) V ∞).symm
  let back := fun P : Form E V 2 => DifferentialForm.pullback eV eV.contMDiff P
  have eid (P : Form E V 2) : back P = P := DifferentialForm.pullback_id P
  have sl' : DensitySlope μ B (T⁻¹ • (back BV - back AV)) := by
    rw [eid, eid]
    exact hsl
  have sol' : RegularMeasureSolution T (back AV) (back BV) μ φ g u := by
    rw [eid, eid]
    exact hsol
  obtain ⟨_, _, H⟩ := H μ hμ T τ hτ sl' φ g u sol'
  have hpull : (fun s => Diffeomorph.pullbackMetricCross (g s)
      (Diffeomorph.refl 𝓘(ℝ, E) V ∞)) = g :=
    funext fun s => Diffeomorph.pullbackMetricCross_refl (g s)
  have hmap : μ.map (Diffeomorph.refl 𝓘(ℝ, E) V ∞).symm = μ := Measure.map_id
  rw [hpull, hmap] at H
  intro πC q
  obtain ⟨hcq, hquot, hsame, H⟩ := H
  refine ⟨hcq, hquot, hsame, ?_⟩
  intro J
  let c := fun p : Y => chartAt E p
  let H₁ := fun (p : Y) (z : E) => PY (q p).val
    (schemeRatios (p₀ ≫ π ≫ i') (aY (q p).val) (pts ((c p).symm z)).val)
  have hgerm (p : Y) : H₁ p =ᶠ[𝓝 (chartAt E p p)] J p := by
    have hp := mem_chart_source E p
    have hsym : Tendsto (c p).symm (𝓝 (c p p)) (𝓝 p) := by
      simpa only [ContinuousAt, (c p).left_inv hp] using
        (c p).continuousAt_symm ((c p).map_source hp)
    filter_upwards [hsym.eventually (hcq.1.continuousAt.eventually (hy (q p)))] with z hz
    have heval : schemeRatios (p₀ ≫ π ≫ i') (aY (q p).val) (pts ((c p).symm z)).val =
        schemeRatios i' (aY (q p).val) (q ((c p).symm z)).val := by
      rw [← Category.assoc]
      funext l
      let hv := MvPolynomial.isHomogeneous_X ℂ (σ := Fin (t + 1))
      exact atlas_patch (gradeℂ t) p' i' (pts ((c p).symm z)).val _
        (Away.isLocalizationElem (𝒜 := gradeℂ t) (hv (aY (q p).val)) (hv l))
    exact (congrArg (PY (q p).val) heval).trans hz.2
  refine ⟨H₁, hgerm, ?_⟩
  obtain ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, heat, proper, mark, hdens⟩ := H
  refine ⟨hmap, W, hW, mem, dense, O, hO, hdo, pcO, k, heat, proper, mark, ?_⟩
  let : MeasurableSpace N := borel N
  intro _ ι ξ
  obtain ⟨hemb, hG, Ψ, hΨ, tr, rest⟩ := hdens
  exact ⟨hemb, hG, Ψ, hΨ, trace_germ tr hgerm, tr.2.2.1, rest⟩

end DifferentialGeometry.PDE.RicciFlow
end
