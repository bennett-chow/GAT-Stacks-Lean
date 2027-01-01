/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.SliceApproximation
import HarmonicMaps.Analysis.Sobolev.CoordinateRepresentatives
import HarmonicMaps.Analysis.Sobolev.CoordinateGraph
import HarmonicMaps.Analysis.Calculus.CoordinateSlices
import HarmonicMaps.Geometry.CubicalSeam
import HarmonicMaps.MeasureTheory.LpRepresentatives
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence
import DifferentialGeometry.Analysis.Parabolic.TimeSobolev.H1.Agmon

/-!
# Common incident traces of one original representative

One prescribed smooth graph approximation gives actual face witnesses with
the original gradients and both inward limits to its SAME literal edge.
Countably many translations give full-measure sets before arbitrary real levels.
The positive-level argument is a private bootstrap, not a competing primary.

The closed scalar-target sibling retains membership at every nonnegative
second depth on almost every first face. Its global compact-source hypotheses
are not a local or vector-target theorem.

Source: Chapter3 V146, l:minimizing:common_incident_traces and
e:minimizing:common_incident_limits. Common-grid selection remains separate.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))
local notation "H" => Lp ℝ 2 (volume : Measure E)

/-- On almost every actual first-coordinate face, the SAME prescribed smooth
sequence defines all normal sections of the original face witness, at every
depth. Each positive depth is the inward L2 limit of that literal limUnder.
The full-measure set of first-coordinate levels is chosen before the normal
interval and its endpoint. Only actual bulk value/tangential graph data are
assumed; no face witness, face gradient, or trace limit is supplied. -/
theorem MemW1pWitness.ae_exists_face_normal_sections_of_summable
    {u : E'' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u)
    {v : ℕ → E'' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E'')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E''))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin (d + 1),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i.succ 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1)) 2
        (volume : Measure E'')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1) - hu.weakGrad x i.succ)
        2 (volume : Measure E'')) atTop (𝓝 0)) :
    ∀ᵐ a : ℝ ∂volume,
      ∃ hs : MemW1pWitness 2
          (fun y : E' => u ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))) univ,
        hs.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          hu.weakGrad ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y)) i.succ)) ∧
        ∀ T : ℝ, 0 < T → ∃ w : timeH1 H T,
          (∀ᵐ b ∂timeMeasure T, (w.toFun b : E → ℝ) =ᵐ[volume] fun z =>
            u ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z)))) ∧
          (∀ᵐ b ∂timeMeasure T, (w.deriv b : E → ℝ) =ᵐ[volume] fun z =>
            hs.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (b, z)) 0) ∧
          (∀ b ∈ Icc (0 : ℝ) T, (w.toFun b : E → ℝ) =ᵐ[volume] fun z =>
            limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z))))) ∧
          ∀ b ∈ Ioc (0 : ℝ) T,
            MemLp (fun z : E => limUnder atTop (fun n =>
              v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
                (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z))))) 2 volume ∧
            Tendsto (fun ε => eLpNorm (fun z : E =>
              limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
                (a, (EuclideanSpace.finSuccEquivProd d).symm (b - ε, z)))) -
              limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
                (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z))))) 2 volume)
              (𝓝[>] 0) (𝓝 0) := by
  have hfaces := hu.ae_exists_slice_graph_convergence_of_summable
    hucpt hv hc hsum hlim hgrad
  filter_upwards [hfaces] with a ha
  obtain ⟨hs, V, hsg, hV, hsumFace, hlimFace, _, hgradFace⟩ := ha
  refine ⟨hs, hsg, ?_⟩
  intro T hT
  let f : ℕ → E' → ℝ := fun n y =>
    v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))
  have hfs (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (f n) :=
    (hv n).comp ((EuclideanSpace.finSuccEquivProd (d + 1)).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id))
  have hfc (n : ℕ) : HasCompactSupport (f n) :=
    EuclideanSpace.hasCompactSupport_finSucc_slice (hc n) a
  have hactual (n : ℕ) (y : E') :
      fderiv ℝ (f n) y (EuclideanSpace.single 0 1) = (V n).weakGrad y 0 := by
    change fderiv ℝ
      (fun z => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, z)))
      y (EuclideanSpace.single 0 1) = _
    rw [EuclideanSpace.fderiv_finSucc_slice_single
      ((hv n).differentiable (by simp) _), hV n]
  have hnormal : Tendsto (fun n => eLpNorm (fun y : E' =>
      fderiv ℝ (f n) y (EuclideanSpace.single 0 1) - hs.weakGrad y 0) 2 volume)
      atTop (𝓝 0) := by
    simpa only [hactual] using (hgradFace 0).2
  have hnormalSum : (∑' n, eLpNorm (fun y : E' =>
      fderiv ℝ (f (n + 1)) y (EuclideanSpace.single 0 1) -
        fderiv ℝ (f n) y (EuclideanSpace.single 0 1)) 2 volume) ≠ ∞ := by
    simpa only [hactual] using (hgradFace 0).1
  obtain ⟨w, hw, hd, _, _⟩ := hs.exists_axial_timeH1 hT
  obtain ⟨_, _, _, _, hR⟩ := hs.exists_uniform_axial_sections_eq_limUnder
    hfs hfc hlimFace hnormal hsumFace hnormalSum hT w hw hd
  refine ⟨w, hw, hd, hR, ?_⟩
  intro b hb
  have hsub : Icc (0 : ℝ) b ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right hb.2
  exact (w.continuousOn_toFun.mono hsub).lp_inward_limit_of_ae_eq hb.1
    (fun t ht => hR t (hsub ht))

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

section OneFace

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))

/-- The SAME smooth limUnder on an actual good slice has an H1 witness with
exactly the original gradient tail. The a.e. map identity is derived from the
original graph limit, not supplied as a representative hypothesis. -/
theorem MemW1pWitness.ae_exists_limUnder_slice_witness
    {u : E' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u)
    {v : ℕ → E' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E'))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin d,
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i.succ 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1)) 2
        (volume : Measure E')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1) - hu.weakGrad x i.succ)
        2 (volume : Measure E')) atTop (𝓝 0)) :
    ∀ᵐ a : ℝ ∂volume,
      ∃ hr : MemW1pWitness 2 (fun y : E => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (a, y)))) univ,
        hr.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin d =>
          hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (a, y)) i.succ)) ∧
        ((fun y : E => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (a, y)))) =ᵐ[volume]
          fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (a, y))) := by
  have hfaces := hu.ae_exists_slice_graph_convergence_of_summable
    hucpt hv hc hsum hlim hgrad
  filter_upwards [hfaces] with a ha
  obtain ⟨hs, _, hsg, _, _, _, hRu, _⟩ := ha
  have heq : (fun y : E => u ((EuclideanSpace.finSuccEquivProd d).symm (a, y)))
      =ᵐ[volume.restrict univ] fun y => limUnder atTop (fun n =>
        v n ((EuclideanSpace.finSuccEquivProd d).symm (a, y))) := by
    simpa only [Measure.restrict_univ] using hRu.symm
  exact ⟨hs.congr heq, hsg, hRu⟩

end OneFace

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

/-- One fixed smooth graph approximation produces common inward L2 traces in
the two standard incident coordinate faces. The two full-measure good-level
sets precede all positive levels, and the common trace is the literal SAME
limUnder, not a newly chosen edge representative. All graph data in the swapped
frame are derived from the original witness and original derivatives. -/
private theorem MemW1pWitness.exists_full_measure_positive_levels_common_incident_trace
    {u : E'' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u)
    {v : ℕ → E'' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E'')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E''))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin (d + 1 + 1),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E'')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume : Measure E'')) atTop (𝓝 0)) :
    ∃ G₁ G₂ : Set ℝ,
      (∀ᵐ a : ℝ ∂volume, a ∈ G₁) ∧ (∀ᵐ b : ℝ ∂volume, b ∈ G₂) ∧
      ∀ a ∈ G₁, ∀ b ∈ G₂, 0 < a → 0 < b →
        let τ : E → ℝ := fun z => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
            (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z))))
        MemLp τ 2 volume ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a, (EuclideanSpace.finSuccEquivProd d).symm (b - ε, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a - ε, (EuclideanSpace.finSuccEquivProd d).symm (b, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) := by
  classical
  have hfirst := hu.ae_exists_face_normal_sections_of_summable
    hucpt hv hc hsum hlim (fun i => hgrad i.succ)
  let e := EuclideanSpace.positiveFaceSwap d
  let U : MemW1pWitness 2 (fun x : E'' => u (e x)) univ :=
    hu.compLinearIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
  let z : ℕ → E'' → ℝ := fun n x => v n (e x)
  have hz (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (z n) := (hv n).comp e.contDiff
  have hzc (n : ℕ) : HasCompactSupport (z n) := (hc n).comp_homeomorph e.toHomeomorph
  have huc : HasCompactSupport (fun x : E'' => u (e x)) :=
    hucpt.comp_homeomorph e.toHomeomorph
  obtain ⟨hsumZ, hlimZ, hgradZ⟩ := hu.summable_graph_comp_coordinatePerm
    hv hsum hlim hgrad (Equiv.swap 0 1)
  have hsecond := U.ae_exists_face_normal_sections_of_summable
    huc hz hzc hsumZ hlimZ (fun i => hgradZ i.succ)
  obtain ⟨G₁, hG₁, hp₁⟩ := hfirst.exists_mem
  obtain ⟨G₂, hG₂, hp₂⟩ := hsecond.exists_mem
  refine ⟨G₁, G₂, hG₁, hG₂, ?_⟩
  intro a ha b hb ha0 hb0
  obtain ⟨_, _, haSection⟩ := hp₁ a ha
  obtain ⟨_, _, _, _, haTrace⟩ := haSection b hb0
  obtain ⟨hτ, hfirstLimit⟩ := haTrace b ⟨hb0, le_rfl⟩
  obtain ⟨_, _, hbSection⟩ := hp₂ b hb
  obtain ⟨_, _, _, _, hbTrace⟩ := hbSection a ha0
  obtain ⟨_, hsecondLimit⟩ := hbTrace a ⟨ha0, le_rfl⟩
  refine ⟨hτ, hfirstLimit, ?_⟩
  simpa only [z, e, EuclideanSpace.positiveFaceSwap_insert_pair] using hsecondLimit

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

section Traces

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

/-- Common inward L2 traces of the SAME literal representative at arbitrary
real good coordinate levels. Only countably many translated good sets are
intersected; the origin is chosen after the two levels, while the sets and
original smooth sequence are fixed before them. -/
theorem MemW1pWitness.exists_full_measure_levels_common_incident_trace
    {u : E'' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u)
    {v : ℕ → E'' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E'')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E''))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin (d + 1 + 1),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E'')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume : Measure E'')) atTop (𝓝 0)) :
    ∃ G₁ G₂ : Set ℝ,
      (∀ᵐ a : ℝ ∂volume, a ∈ G₁) ∧ (∀ᵐ b : ℝ ∂volume, b ∈ G₂) ∧
      ∀ a ∈ G₁, ∀ b ∈ G₂,
        let τ : E → ℝ := fun z => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
            (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z))))
        MemLp τ 2 volume ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a, (EuclideanSpace.finSuccEquivProd d).symm (b - ε, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            limUnder atTop (fun n => v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a - ε, (EuclideanSpace.finSuccEquivProd d).symm (b, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) := by
  classical
  let c : ℕ → E'' := fun N => (EuclideanSpace.finSuccEquivProd (d + 1)).symm
    (-(N : ℝ), (EuclideanSpace.finSuccEquivProd d).symm (-(N : ℝ), 0))
  let A (N : ℕ) : E'' ≃ᵃⁱ[ℝ] E'' := AffineIsometryEquiv.constVAdd ℝ E'' (c N)
  let U (N : ℕ) : MemW1pWitness 2 (fun x : E'' => u (A N x)) univ :=
    hu.compAffineIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) (A N)
  let z : ℕ → ℕ → E'' → ℝ := fun N n x => v n (A N x)
  have hz (N n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (z N n) :=
    (hv n).comp (A N).toContinuousAffineEquiv.toContinuousAffineMap.contDiff
  have hzc (N n : ℕ) : HasCompactSupport (z N n) :=
    (hc n).comp_homeomorph (A N).toHomeomorph
  have huc (N : ℕ) : HasCompactSupport (fun x : E'' => u (A N x)) :=
    hucpt.comp_homeomorph (A N).toHomeomorph
  have hgraph (N : ℕ) := hu.summable_graph_comp_signedAffine hv hsum hlim hgrad
    (A N) id (fun _ => false) (fun _ => rfl)
  have hex (N : ℕ) := (U N).exists_full_measure_positive_levels_common_incident_trace
    (huc N) (hz N) (hzc N) (hgraph N).1 (hgraph N).2.1 (hgraph N).2.2
  choose F₁ F₂ hF₁ hF₂ htrace using hex
  let G₁ : Set ℝ := {a | ∀ N : ℕ, a + (N : ℝ) ∈ F₁ N}
  let G₂ : Set ℝ := {b | ∀ N : ℕ, b + (N : ℝ) ∈ F₂ N}
  refine ⟨G₁, G₂, ?_, ?_, ?_⟩
  · exact ae_all_iff.mpr fun N =>
      (measurePreserving_add_right (volume : Measure ℝ) (N : ℝ)).quasiMeasurePreserving.ae
        (hF₁ N)
  · exact ae_all_iff.mpr fun N =>
      (measurePreserving_add_right (volume : Measure ℝ) (N : ℝ)).quasiMeasurePreserving.ae
        (hF₂ N)
  · intro a ha b hb
    obtain ⟨N, hN⟩ := exists_nat_gt (max (-a) (-b))
    have haN : 0 < a + (N : ℝ) := by
      have h := lt_of_le_of_lt (le_max_left (-a) (-b)) hN
      linarith
    have hbN : 0 < b + (N : ℝ) := by
      have h := lt_of_le_of_lt (le_max_right (-a) (-b)) hN
      linarith
    have h := htrace N (a + (N : ℝ)) (ha N) (b + (N : ℝ)) (hb N) haN hbN
    have hinsert (r s : ℝ) (w : E) :
        A N ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
          (r, (EuclideanSpace.finSuccEquivProd d).symm (s, w))) =
        (EuclideanSpace.finSuccEquivProd (d + 1)).symm
          (r - (N : ℝ), (EuclideanSpace.finSuccEquivProd d).symm (s - (N : ℝ), w)) := by
      ext k
      refine Fin.cases ?_ (fun l => Fin.cases ?_ (fun j => ?_) l) k
      · change -(N : ℝ) + r = r - (N : ℝ)
        ring
      · change -(N : ℝ) + s = s - (N : ℝ)
        ring
      · change 0 + w j = w j
        exact zero_add _
    have hcancel (r ε : ℝ) : r + (N : ℝ) - ε - (N : ℝ) = r - ε := by ring
    simpa only [z, hinsert, add_sub_cancel_right, hcancel] using h

end Traces

section Faces

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

/-- The arbitrary-real-level common trace and both literal H1 faces live on
one pair of full-measure sets. Face witnesses retain the original/adjoint
stored gradient tails, using the original-frame E good sets rather than
translating a new witness back from each auxiliary integer origin. -/
theorem MemW1pWitness.exists_full_measure_faces_common_incident_trace
    {u : E'' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u)
    {v : ℕ → E'' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E'')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E''))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin (d + 1 + 1),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E'')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume : Measure E'')) atTop (𝓝 0)) :
    let e := EuclideanSpace.positiveFaceSwap d
    let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
    ∃ G₁ G₂ : Set ℝ,
      (∀ᵐ a : ℝ ∂volume, a ∈ G₁) ∧ (∀ᵐ b : ℝ ∂volume, b ∈ G₂) ∧
      (∀ a ∈ G₁, ∃ ha : MemW1pWitness 2
          (fun y : E' => R ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))) univ,
        ha.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          hu.weakGrad ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y)) i.succ)) ∧
        ((fun y : E' => R ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y)))
          =ᵐ[volume] fun y => u ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y)))) ∧
      (∀ b ∈ G₂, ∃ hb : MemW1pWitness 2
          (fun y : E' => R (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y))))
          univ,
        hb.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          (e.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
            (hu.weakGrad (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y)))))
              i.succ)) ∧
        ((fun y : E' => R (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y))))
          =ᵐ[volume] fun y => u (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y))))) ∧
      ∀ a ∈ G₁, ∀ b ∈ G₂,
        let τ : E → ℝ := fun z => R ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
          (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z)))
        MemLp τ 2 volume ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            R ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a, (EuclideanSpace.finSuccEquivProd d).symm (b - ε, z))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            R ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a - ε, (EuclideanSpace.finSuccEquivProd d).symm (b, z))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) := by
  classical
  let e := EuclideanSpace.positiveFaceSwap d
  let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
  change ∃ G₁ G₂ : Set ℝ, _
  obtain ⟨G₁, G₂, hG₁, hG₂, htrace⟩ :=
    hu.exists_full_measure_levels_common_incident_trace hucpt hv hc hsum hlim hgrad
  have hfirst := hu.ae_exists_limUnder_slice_witness
    hucpt hv hc hsum hlim (fun i => hgrad i.succ)
  let U : MemW1pWitness 2 (fun x : E'' => u (e x)) univ :=
    hu.compLinearIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
  let z : ℕ → E'' → ℝ := fun n x => v n (e x)
  have hz (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (z n) := (hv n).comp e.contDiff
  have hzc (n : ℕ) : HasCompactSupport (z n) := (hc n).comp_homeomorph e.toHomeomorph
  have huc : HasCompactSupport (fun x : E'' => u (e x)) :=
    hucpt.comp_homeomorph e.toHomeomorph
  obtain ⟨hsumZ, hlimZ, hgradZ⟩ := hu.summable_graph_comp_coordinatePerm
    hv hsum hlim hgrad (Equiv.swap 0 1)
  have hsecond := U.ae_exists_limUnder_slice_witness
    huc hz hzc hsumZ hlimZ (fun i => hgradZ i.succ)
  obtain ⟨F₁, hF₁, hp₁⟩ := hfirst.exists_mem
  obtain ⟨F₂, hF₂, hp₂⟩ := hsecond.exists_mem
  refine ⟨G₁ ∩ F₁, G₂ ∩ F₂, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hG₁, hF₁] with a ha hf
    exact ⟨ha, hf⟩
  · filter_upwards [hG₂, hF₂] with b hb hf
    exact ⟨hb, hf⟩
  · intro a ha
    exact hp₁ a ha.2
  · intro b hb
    obtain ⟨hr, hrg, heq⟩ := hp₂ b hb.2
    refine ⟨hr, ?_, heq⟩
    simpa only [U, MemW1pWitness.compLinearIsometryEquiv_weakGrad] using hrg
  · intro a ha b hb
    exact htrace a ha.1 b hb.1


end Faces
end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

namespace DeGiorgi

private theorem ae_ae_mem_finSucc_slice {d : ℕ}
    {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} {K : Set ℝ}
    (hf : ∀ᵐ x ∂volume, f x ∈ K) :
    ∀ᵐ a : ℝ ∂volume, ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      f ((EuclideanSpace.finSuccEquivProd d).symm (a, y)) ∈ K := by
  have he : MeasurePreserving
      (EuclideanSpace.finSuccEquivProd d).toHomeomorph.toMeasurableEquiv
      volume ((volume : Measure ℝ).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  exact Measure.ae_ae_of_ae_prod (he.symm.quasiMeasurePreserving.ae hf)

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

/-- On almost every first-coordinate face, the SAME literal representative
retains the original closed target at EVERY nonnegative second depth. The
good first-coordinate set precedes the second depth, including zero. No
target membership is assumed for any smooth approximant or for an edge. -/
theorem MemW1pWitness.ae_forall_nonneg_incident_limUnder_mem_closed
    {u : E'' → ℝ} (hu : MemW1pWitness 2 u univ) (hucpt : HasCompactSupport u)
    {v : ℕ → E'' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E'')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E''))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin (d + 1),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i.succ 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1)) 2
        (volume : Measure E'')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1) - hu.weakGrad x i.succ)
        2 (volume : Measure E'')) atTop (𝓝 0))
    {K : Set ℝ} (hK : IsClosed K) (huK : ∀ᵐ x ∂volume, u x ∈ K) :
    ∀ᵐ a : ℝ ∂volume, ∀ b : ℝ, 0 ≤ b →
      ∀ᵐ z : E ∂volume, limUnder atTop (fun n =>
        v n ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
          (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z)))) ∈ K := by
  have hfaces := hu.ae_exists_face_normal_sections_of_summable
    hucpt hv hc hsum hlim hgrad
  have htarget := ae_ae_mem_finSucc_slice (d := d + 1) (f := u) huK
  filter_upwards [hfaces, htarget] with a ha haK
  intro b hb
  have hT : 0 < b + 1 := by linarith only [hb]
  obtain ⟨_, _, hsections⟩ := ha
  obtain ⟨w, hw, _, hR, _⟩ := hsections (b + 1) hT
  have hraw : ∀ᵐ t : ℝ ∂volume, ∀ᵐ z : E ∂volume,
      u ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
        (a, (EuclideanSpace.finSuccEquivProd d).symm (t, z))) ∈ K :=
    ae_ae_mem_finSucc_slice (d := d)
      (f := fun y : E' => u ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))) haK
  have hrawT : ∀ᵐ t ∂timeMeasure (b + 1), ∀ᵐ z : E ∂volume,
      u ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
        (a, (EuclideanSpace.finSuccEquivProd d).symm (t, z))) ∈ K :=
    ae_restrict_of_ae hraw
  have hwK : ∀ᵐ t ∂timeMeasure (b + 1), ∀ᵐ z : E ∂volume, w.toFun t z ∈ K := by
    filter_upwards [hw, hrawT] with t ht htK
    filter_upwards [ht, htK] with z hz hzK
    rwa [hz]
  have hall := w.continuousOn_toFun.forall_ae_mem_closed_Icc hT hK hwK
  have hbT : b ∈ Icc (0 : ℝ) (b + 1) := ⟨hb, by linarith only⟩
  filter_upwards [hR b hbT, hall b hbT] with z hz hzK
  rwa [← hz]

end DeGiorgi
end
