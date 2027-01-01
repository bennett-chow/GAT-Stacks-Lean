/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInduced
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner

/-! # Measurable tangent frames and regular subcharts -/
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

/-- A single measurable orthonormal frame on the regular part.
Every chart gives the same tangent plane, including on overlaps. -/
def nativeDiscMarkingFramed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S U : Set E) (x : E) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  ∃ (j : ℕ) (K t : Set E) (μ : Measure E) (v : E → Fin j → E),
    let D := EuclideanSpace ℂ (Fin j)
    0 < j ∧ IsCompact K ∧ K ⊆ U ∧ K ∈ 𝓝 x ∧ t.Countable ∧
    IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ K ∩ S) ∧
    (∀ i, Measurable (fun z => v z i)) ∧ (∀ z ∈ K ∩ S, Orthonormal ℂ (v z)) ∧
    (∀ᶠ y in 𝓝[K ∩ S] x,
      ∃ (G : D → E) (b : D) (W : Set D), IsOpen W ∧ b ∈ W ∧ Measurable G ∧ G b = y ∧
        ContDiffAt ℝ 1 G b ∧ Function.Injective (fderiv ℝ G b) ∧
        Measure.map G ((volume.restrict W).withDensity
          (fun z => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
            (U := D) (V := E) (fderiv ℝ G z).toLinearMap))) ≤ μ) ∧
    ∃ (O : t → Set E) (W : t → Set D) (G : t → D → E) (P : t → E → D),
      K ∩ S ⊆ ⋃ a, O a ∧
      ∀ a, IsOpen (O a) ∧ IsOpen (W a) ∧ G a '' W a = S ∩ O a ∧
        Measurable (G a) ∧ Measurable (P a) ∧
        (∀ z ∈ O a, ContDiffAt ℂ 2 (P a) z) ∧
        (∀ b ∈ W a, ContDiffAt ℂ 2 (G a) b ∧ P a (G a b) = b ∧
          Function.Injective (fderiv ℂ (G a) b) ∧
          (G a b ∈ K → Submodule.span ℂ (range (v (G a b))) =
            LinearMap.range (fderiv ℂ (G a) b).toLinearMap)) ∧
        μ.restrict (O a) = Measure.map (G a)
          ((volume.restrict (W a ∩ G a ⁻¹' K)).withDensity
            (fun b => ENNReal.ofReal (LinearMap.normDet (𝕜 := ℝ)
              (U := D) (V := E) (fderiv ℝ (G a) b).toLinearMap)))

/-- Identify the tangent frame and the local measures required
at regular points approaching the missing center. -/
def nativeDiscMarkingFramesContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (S U : Set E) (x : E), nativeDiscMarkingInducedVolume S U x → nativeDiscMarkingFramed S U x

open InnerProductSpace

section
variable {j : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
local notation "D" => EuclideanSpace ℂ (Fin j)

private lemma frame_span (L : D →L[ℂ] F) (hi : Function.Injective L) :
    let e := EuclideanSpace.basisFun (Fin j) ℂ
    let w := gramSchmidtNormed ℂ (fun i => L (e i))
    Orthonormal ℂ w ∧ Submodule.span ℂ (range w) = LinearMap.range L.toLinearMap := by
  intro e w
  have hl : LinearIndependent ℂ (fun i => L (e i)) :=
    e.orthonormal.linearIndependent.map' L.toLinearMap (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨gramSchmidtNormed_orthonormal hl, ?_⟩
  unfold w
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]
  have he : Submodule.span ℂ (range e) = ⊤ := e.toBasis.span_eq
  rw [show range (fun i => L (e i)) = L.toLinearMap '' range e from range_comp _ _,
    ← Submodule.map_span, he, Submodule.map_top]

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]

private lemma measurable_frame {X : Type*} [MeasurableSpace X] (f : X → Fin j → F)
    (hf : ∀ i, Measurable (fun z => f z i)) (n : Fin j) :
    Measurable (fun z => gramSchmidtNormed ℂ (f z) n) := by
  have h (k : Fin j) : Measurable (fun z => gramSchmidt ℂ (f z) k) := by
    have hlt : WellFounded ((· < ·) : Fin j → Fin j → Prop) := wellFounded_lt
    induction k using hlt.induction with
    | h k ih =>
      have he (z) := eq_sub_of_add_eq (gramSchmidt_def'' ℂ (f z) k).symm
      simp_rw [he]
      refine (hf k).sub (Finset.measurable_fun_sum _ fun i hi => ?_)
      have hm := ih i (Finset.mem_Iio.mp hi)
      fun_prop
  have hm := h n
  unfold gramSchmidtNormed
  fun_prop
end

section
variable {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

private lemma injective_chart {W : Set D} {G : D → F} {P : F → D} {b : D}
    (ho : IsOpen W) (hb : b ∈ W) (hd : DifferentiableAt ℂ G b)
    (hp : DifferentiableAt ℂ P (G b)) (hr : ∀ u ∈ W, P (G u) = u) :
    Function.Injective (fderiv ℂ G b) := by
  have he : P ∘ G =ᶠ[𝓝 b] id := by
    filter_upwards [ho.mem_nhds hb] with u hu
    exact hr u hu
  have hf := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ hp hd, fderiv_id] at hf
  intro u v huv
  have hh := congrArg (fderiv ℂ P (G b)) huv
  exact (DFunLike.congr_fun hf u).symm.trans (hh.trans (DFunLike.congr_fun hf v))

private lemma tangent_inclusion {W L : Set D} {S V : Set F}
    {G H : D → F} {P : F → D} {b c : D} (hw : IsOpen W) (hv : IsOpen V)
    (hb : b ∈ W) (hc : c ∈ L) (hgs : MapsTo G W S) (hhs : H '' L = S ∩ V)
    (he : G b = H c) (hg : DifferentiableAt ℂ G b) (hh : DifferentiableAt ℂ H c)
    (hp : ∀ z ∈ V, DifferentiableAt ℂ P z) (hr : ∀ u ∈ L, P (H u) = u) :
    LinearMap.range (fderiv ℂ G b).toLinearMap ≤ LinearMap.range (fderiv ℂ H c).toLinearMap := by
  have hz : G b ∈ V := by
    have ht : G b ∈ S ∩ V := by rw [← hhs]; exact ⟨c, hc, he.symm⟩
    exact ht.2
  have hid : H ∘ (P ∘ G) =ᶠ[𝓝 b] G := by
    filter_upwards [hw.mem_nhds hb, hg.continuousAt.preimage_mem_nhds
      (hv.mem_nhds hz)] with u hu hu'
    have hm : G u ∈ H '' L := by rw [hhs]; exact ⟨hgs hu, hu'⟩
    obtain ⟨w, hw', hw''⟩ := hm
    simp only [Function.comp_apply, ← hw'', hr w hw']
  have hc' : (P ∘ G) b = c := by rw [Function.comp_apply, he, hr c hc]
  have hf := hid.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (hc'.symm ▸ hh : DifferentiableAt ℂ H ((P ∘ G) b))
    ((hp _ hz).comp _ hg), hc'] at hf
  rintro _ ⟨u, rfl⟩
  exact ⟨fderiv ℂ (P ∘ G) b u, DFunLike.congr_fun hf u⟩
end

private lemma select_frame {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℂ F] [Countable ι] {j : ℕ}
    (V : ι → Set F) (G : ι → EuclideanSpace ℂ (Fin j) → F)
    (P : ι → F → EuclideanSpace ℂ (Fin j)) (hd : Pairwise (fun a b => Disjoint (V a) (V b)))
    (hm : ∀ a, MeasurableSet (V a)) (hp : ∀ a, Measurable (P a))
    (hi : ∀ a, ∀ z ∈ V a, Function.Injective (fderiv ℂ (G a) (P a z))) :
    ∃ v : F → Fin j → F, (∀ i, Measurable (fun z => v z i)) ∧
      ∀ a, ∀ z ∈ V a, Orthonormal ℂ (v z) ∧
        Submodule.span ℂ (range (v z)) = LinearMap.range (fderiv ℂ (G a) (P a z)).toLinearMap := by
  let : ProperSpace F := FiniteDimensional.proper ℂ F
  let e := EuclideanSpace.basisFun (Fin j) ℂ
  let f := fun a z i => fderiv ℂ (G a) (P a z) (e i)
  let w := fun a z => gramSchmidtNormed ℂ (f a z)
  have hf (a i) : Measurable (fun z => f a z i) :=
    (measurable_fderiv_apply_const ℂ (G a) (e i)).comp (hp a)
  let v := fun z i => ∑' a, (V a).indicator (fun y => w a y i) z
  refine ⟨v, fun i => Measurable.tsum fun a =>
    (measurable_frame (f a) (hf a) i).indicator (hm a), ?_⟩
  intro a z hz
  have he : v z = w a z := by
    ext i
    unfold v
    rw [tsum_eq_single a, indicator_of_mem hz]
    intro b hb
    exact indicator_of_notMem (fun h => disjoint_left.mp (hd hb) h hz) _
  rw [he]
  exact frame_span _ (hi a z hz)

open private graph_volume graph_volume_restrict from
  RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingInduced

/-- Form the frame on disjoint pieces and transport only the plane
on overlaps. Restrict to the interior to obtain open subcharts. -/
theorem native_disc_marking_frames : nativeDiscMarkingFramesContract := by
  intro E _ _ _ S U x h
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
  obtain ⟨j, K, t, μ, hj, hK, hu, hx, ht, hf, ha, O, V, W, G, P, hv, hd, hs⟩ := h
  let : Countable t := ht.to_subtype
  have hW (a) := (hs a).2.1
  have hgo (a) := (hs a).2.2.1
  have hg (a) := (hs a).2.2.2.1
  have hp (a) := (hs a).2.2.2.2.2.1
  have hr (a) := (hs a).2.2.2.2.2.2.1
  have hV (a) := (hs a).2.2.2.2.2.2.2
  have hgs (a) {b} (hb : b ∈ W a) : G a b ∈ S ∩ O a := by
    rw [← hgo a]
    exact ⟨b, hb, rfl⟩
  have hin (a) (b) (hb : b ∈ W a) : Function.Injective (fderiv ℂ (G a) b) :=
    injective_chart (hW a) hb ((hr a b hb).1.differentiableAt (by decide))
      ((hp a _ (hgs a hb).2).differentiableAt (by decide)) (fun u h => (hr a u h).2)
  have hvp (a) (z) (hz : z ∈ V a) : P a z ∈ W a ∧ G a (P a z) = z := by
    have hzs : z ∈ K ∩ S := hv ▸ mem_iUnion.mpr ⟨a, hz⟩
    have hz' : z ∈ G a '' W a := by rw [hgo]; exact ⟨hzs.2, (hV a).2.1 hz⟩
    obtain ⟨b, hb, rfl⟩ := hz'
    rw [(hr a b hb).2]
    exact ⟨hb, rfl⟩
  obtain ⟨v, hm, hvv⟩ := select_frame V G P hd (fun a => (hV a).1)
    (fun a => (hs a).2.2.2.2.1) (fun a z hz => hin a _ (hvp a z hz).1)
  have hcov : K ∩ S ⊆ ⋃ a, O a := by
    rw [← hv]
    exact iUnion_mono fun a => (hV a).2.1
  refine ⟨j, K, t, μ, v, hj, hK, hu, hx, ht, hf, ha, hm, ?_, ?_, O, W, G, P, hcov, ?_⟩
  · intro z hz
    obtain ⟨a, ha'⟩ := mem_iUnion.mp (hv.symm ▸ hz : z ∈ ⋃ a, V a)
    exact (hvv a z ha').1
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (interior_mem_nhds.mpr hx)]
      with y hy hy'
    obtain ⟨a, ho⟩ := mem_iUnion.mp (hcov hy)
    have hyG : y ∈ G a '' W a := by rw [hgo]; exact ⟨hy.2, ho⟩
    obtain ⟨b, hb, rfl⟩ := hyG
    let R := W a ∩ G a ⁻¹' interior K
    have hR : IsOpen R := by
      apply isOpen_iff_mem_nhds.mpr
      intro c hc
      exact inter_mem ((hW a).mem_nhds hc.1) ((hr a c hc.1).1.continuousAt.preimage_mem_nhds
        (isOpen_interior.mem_nhds hc.2))
    refine ⟨G a, b, R, hR, ⟨hb, hy'⟩, hg a, rfl, ?_, ?_, ?_⟩
    · exact ((hr a b hb).1.restrict_scalars ℝ).of_le (by decide)
    · rw [((hr a b hb).1.differentiableAt (by decide)).fderiv_restrictScalars ℝ]
      exact hin a b hb
    · change graph_volume (G a) (W a ∩ G a ⁻¹' interior K) ≤ μ
      have he : μ.restrict (O a) = graph_volume (G a) (W a ∩ G a ⁻¹' K) := (hV a).2.2
      rw [← graph_volume_restrict (hg a) (W a) hK.measurableSet] at he
      rw [← graph_volume_restrict (hg a) (W a) isOpen_interior.measurableSet,
        ← Measure.restrict_restrict_of_subset (interior_subset : interior K ⊆ K), ← he]
      exact Measure.restrict_le_self.trans Measure.restrict_le_self
  have hle (a c : t) (b u) (hb : b ∈ W a) (hu' : u ∈ W c) (he : G a b = G c u) :=
    tangent_inclusion (P := P c) (hW a) (hs c).1 hb hu' (fun _ h => (hgs a h).1)
      (hgo c) he ((hr a b hb).1.differentiableAt (by decide))
      ((hr c u hu').1.differentiableAt (by decide))
      (fun z hz => (hp c z hz).differentiableAt (by decide)) (fun w hw => (hr c w hw).2)
  intro a
  refine ⟨(hs a).1, hW a, hgo a, hg a, (hs a).2.2.2.2.1, hp a, ?_, (hV a).2.2⟩
  intro b hb
  refine ⟨(hr a b hb).1, (hr a b hb).2, hin a b hb, ?_⟩
  intro hk
  have hmem : G a b ∈ ⋃ c, V c := by rw [hv]; exact ⟨hk, (hgs a hb).1⟩
  obtain ⟨c, hc⟩ := mem_iUnion.mp hmem
  obtain ⟨hw, he⟩ := hvp c _ hc
  rw [(hvv c _ hc).2]
  exact le_antisymm (hle c a _ _ hw hb he) (hle a c _ _ hb hw he.symm)

end DifferentialGeometry.PDE.RicciFlow
end
