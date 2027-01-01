/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.CubicalIncidentTraces
import HarmonicMaps.Analysis.Sobolev.CubicalRadial
import HarmonicMaps.Analysis.Sobolev.AffineIsometryPullback
import HarmonicMaps.Analysis.Sobolev.CoordinateFaceCost
import HarmonicMaps.Geometry.CubicalFaceMeasure
import HarmonicMaps.MeasureTheory.CoordinateLattice
import DifferentialGeometry.Analysis.Sobolev.Euclidean.WitnessCongruence


/-!
# One actual two-map cubical lattice with costs and common traces

Original signed-level data precede every grid choice. The AE centered primary
retains the original values, exact tangential gradients and common inward
traces of each prescribed representative. The two-map consequence selects one
offset with the exact combined cost, and controls every actual fixed face by
its correctly identified physical hyperplane cost.

The finite-cell consequence bounds the actual total face cost by twice the
same unoriented hyperplane sum, using disjoint physical transverse patches.
A complete lower-dimensional H1 skeleton and target-valued collar remain separate.
Source: Chapter3, l:minimizing:common_incident_traces and the application after
l:minimizing:actual_tangential_grid, complete working revision V210.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

/-- Almost every original-coordinate lattice has actual H1 incident faces, exact
original adjoint gradient tails, and common inward L2 traces of the SAME R
in every fixed signed pair frame. The offset precedes all frame and integer
choices; no trace or compatibility premise is assumed. -/
theorem MemW1pWitness.ae_signed_coordinate_lattice_incident_faces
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
        2 (volume : Measure E'')) atTop (𝓝 0))
    (ℓ : ℝ) :
    ∀ᵐ o : Fin (d + 2) → ℝ ∂volume,
      ∀ (i j : Fin (d + 2)) (negI negJ : Bool) (k l : ℤ),
      let A := (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv
      let L := A.toContinuousAffineEquiv.toContinuousAffineMap.contLinear
      let e := EuclideanSpace.positiveFaceSwap d
      let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
      let α := if negI then -(o i + ℓ * (k : ℝ)) else o i + ℓ * (k : ℝ)
      let β := if negJ then -(o j + ℓ * (l : ℝ)) else o j + ℓ * (l : ℝ)
      (∃ ha : MemW1pWitness 2
          (fun y : E' => R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (α, y)))) univ,
        ha.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          (L.adjoint (hu.weakGrad
            (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (α, y))))) i.succ)) ∧
        ((fun y : E' => R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (α, y))))
          =ᵐ[volume] fun y => u (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (α, y))))) ∧
      (∃ hb : MemW1pWitness 2
          (fun y : E' => R (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (β, y)))))
          univ,
        hb.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          (e.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
            (L.adjoint (hu.weakGrad
              (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (β, y)))))))
              i.succ)) ∧
        ((fun y : E' => R (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (β, y)))))
          =ᵐ[volume] fun y => u (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (β, y)))))) ∧
        let τ : E → ℝ := fun z => R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
          (α, (EuclideanSpace.finSuccEquivProd d).symm (β, z))))
        MemLp τ 2 volume ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (α, (EuclideanSpace.finSuccEquivProd d).symm (β - ε, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (α - ε, (EuclideanSpace.finSuccEquivProd d).symm (β, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) := by
  classical
  have hex (i j : Fin (d + 2)) (negI negJ : Bool) :=
    hu.exists_full_measure_faces_translated_signed_incident_trace
      hucpt hv hc hsum hlim hgrad i j negI negJ (0 : E'')
  choose G₁ G₂ hG₁ hG₂ hface₁ hface₂ htrace using hex
  let G : (Bool × Fin (d + 2) × Fin (d + 2) × Bool × Bool) → Set ℝ := fun q =>
    if q.1 then G₂ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
    else G₁ q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2
  have hG (q : Bool × Fin (d + 2) × Fin (d + 2) × Bool × Bool) :
      ∀ᵐ t : ℝ ∂volume, t ∈ G q := by
    rcases q with ⟨side, i, j, negI, negJ⟩
    cases side
    · exact hG₁ i j negI negJ
    · exact hG₂ i j negI negJ
  have hoff := ae_forall_signed_coordinate_lattice_mem (d := d + 2) ℓ G hG
  filter_upwards [hoff] with o hall
  intro i j negI negJ k l
  let α := if negI then -(o i + ℓ * (k : ℝ)) else o i + ℓ * (k : ℝ)
  let β := if negJ then -(o j + ℓ * (l : ℝ)) else o j + ℓ * (l : ℝ)
  have hα : α ∈ G₁ i j negI negJ := hall i (false, i, j, negI, negJ) k negI
  have hβ : β ∈ G₂ i j negI negJ := hall j (true, i, j, negI, negJ) l negJ
  have h := And.intro (hface₁ i j negI negJ α hα)
    (And.intro (hface₂ i j negI negJ β hβ) (htrace i j negI negJ α hα β hβ))
  have hzero : (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ E'' 0) =
      (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv := by
    ext x : 1
    change 0 + (EuclideanSpace.signedPairChart i j negI negJ).symm x = _
    exact zero_add _
  dsimp only at h ⊢
  rw [hzero] at h
  exact h

end DeGiorgi
end


noncomputable section
open Filter MeasureTheory Set
open EuclideanSpace
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

private theorem centered_face_with_original_gradient
    (R u : E'' → ℝ) (G : E'' → E'') (A : E'' ≃ₗᵢ[ℝ] E'')
    (c : E'') (h : ℝ)
    (hf : MemW1pWitness 2 (fun y : E' =>
      R (A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, y)))) univ)
    (hgrad : hf.weakGrad = fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
      (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
        (G (A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, y))))) k.succ))
    (hvalue : (fun y : E' =>
      R (A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, y)))) =ᵐ[volume]
      fun y => u (A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, y)))) :
    ∃ hg : MemW1pWitness 2 (fun y : E' =>
      R (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y)))) univ,
      hg.weakGrad = (fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
        (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          (G (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))) k.succ)) ∧
      ((fun y : E' => R (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))
        =ᵐ[volume] fun y => u (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y)))) := by
  let b : E' := WithLp.toLp 2 (fun k : Fin (d + 1) => A c k.succ)
  let e := AffineIsometryEquiv.constVAdd ℝ E' b
  let hg := hf.compAffineIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
  have hpoint (y : E') : c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y)) =
      A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, e y)) := by
    apply A.injective
    simp only [map_add, LinearIsometryEquiv.apply_symm_apply]
    ext k
    refine Fin.cases ?_ (fun i => ?_) k <;> rfl
  let hk : MemW1pWitness 2 (fun y : E' =>
      R (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y)))) univ :=
    hg.congr (Filter.Eventually.of_forall fun y => congrArg R (hpoint y).symm)
  refine ⟨hk, ?_, ?_⟩
  · funext y
    change e.toContinuousAffineEquiv.toContinuousAffineMap.contLinear.adjoint
      (hf.weakGrad (e y)) = _
    have hlin : e.toContinuousAffineEquiv.toContinuousAffineMap.contLinear =
        ContinuousLinearMap.id ℝ E' := by
      ext x k
      rfl
    rw [hlin, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    simp only [hgrad, ← hpoint]
  · filter_upwards [e.measurePreserving.quasiMeasurePreserving.ae hvalue] with y hy
    change R (A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, e y))) =
      u (A.symm ((finSuccEquivProd (d + 1)).symm (A c 0 + h, e y))) at hy
    rw [← hpoint] at hy
    exact hy

/-- Almost every offset retains the original face gradients and values,
as well as the same representative's common incident traces. The real mesh
is arbitrary; positivity is needed only when selecting a fundamental cube. -/
theorem MemW1pWitness.ae_centered_coordinate_lattice_face_inventory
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
        2 (volume : Measure E'')) atTop (𝓝 0))
    (ℓ : ℝ) :
    ∀ᵐ o : Fin (d + 2) → ℝ ∂volume,
      ∀ z : Fin (d + 2) → ℤ,
      let c : E'' := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      let h := ℓ / 2
      let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
      let Φ : E'' → ℝ := fun x => R (c + x)
      ∃ hf : ∀ f : Fin (d + 2) × Bool,
        MemW1pWitness 2 (cubeFaceValue h Φ f)
          {y : E' | ∀ k, |y k| < h},
      (∀ f : Fin (d + 2) × Bool,
        let A := fixedSignedFaceChart f.1 f.2
        (hf f).weakGrad = (fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
          (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
            (hu.weakGrad (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))) k.succ)) ∧
        (cubeFaceValue h Φ f =ᵐ[volume.restrict {y : E' | ∀ k, |y k| < h}]
          fun y => u (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))) ∧
      ∀ (i j : Fin (d + 2)), i ≠ j → ∀ (negI negJ : Bool)
        (s : ℝ), 0 < s → s < h →
        ∃ τ : E → ℝ,
          τ = (fun w => Φ ((signedPairChart i j negI negJ).symm
            ((finSuccEquivProd (d + 1)).symm (h, (finSuccEquivProd d).symm (h, w))))) ∧
          MemLp τ 2 (volume.restrict {w : E | ∀ k, |w k| < s}) ∧
          Tendsto (fun ε => eLpNorm (fun w : E =>
            Φ ((signedPairChart i j negI negJ).symm ((finSuccEquivProd (d + 1)).symm
              (h, (finSuccEquivProd d).symm (h - ε, w)))) - τ w) 2
            (volume.restrict {w : E | ∀ k, |w k| < s})) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun w : E =>
            Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap d
              ((finSuccEquivProd (d + 1)).symm
                (h, (finSuccEquivProd d).symm (h - ε, w))))) - τ w) 2
            (volume.restrict {w : E | ∀ k, |w k| < s})) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hoff := hu.ae_signed_coordinate_lattice_incident_faces
    hucpt hv hc hsum hlim hgrad ℓ
  filter_upwards [hoff] with o hall
  intro z
  let c : E'' := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
  let h := ℓ / 2
  let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
  let Φ : E'' → ℝ := fun x => R (c + x)
  have hfaces (f : Fin (d + 2) × Bool) :
      ∃ hf : MemW1pWitness 2 (cubeFaceValue h Φ f) {y : E' | ∀ k, |y k| < h},
        let A := fixedSignedFaceChart f.1 f.2
        hf.weakGrad = (fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
          (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
            (hu.weakGrad (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))) k.succ)) ∧
        (cubeFaceValue h Φ f =ᵐ[volume.restrict {y : E' | ∀ k, |y k| < h}]
          fun y => u (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y)))) := by
    let i := f.1
    let j : Fin (d + 2) := if i = 0 then 1 else 0
    have hij : i ≠ j := by
      by_cases hi : i = 0
      · simp only [j, hi, ite_true]
        norm_num
      · simpa only [j, ite_eq_right hi] using hi
    let A := fixedSignedFaceChart i f.2
    let k : ℤ := if f.2 then z i else z i + 1
    have hα : A c 0 + h =
        (if f.2 then -(o i + ℓ * (k : ℝ)) else o i + ℓ * (k : ℝ)) := by
      have he := signedPairChart_grid_face_level_zero hij f.2 false o ℓ z
      change (signedPairChart i j f.2 false) c 0 + h = _
      cases hf : f.2
      · simpa only [c, h, k, hf, Bool.false_eq_true, ite_false] using he
      · simpa only [c, h, k, hf, ite_true] using he
    let α := if f.2 then -(o i + ℓ * (k : ℝ)) else o i + ℓ * (k : ℝ)
    have hpall := (hall i j f.2 false k 0).1
    change ∃ hp : MemW1pWitness 2 (fun y : E' =>
      R (A.symm ((finSuccEquivProd (d + 1)).symm (α, y)))) univ,
      hp.weakGrad = (fun y => WithLp.toLp 2 (fun q : Fin (d + 1) =>
        (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          (hu.weakGrad (A.symm ((finSuccEquivProd (d + 1)).symm (α, y))))) q.succ)) ∧
      ((fun y : E' => R (A.symm ((finSuccEquivProd (d + 1)).symm (α, y)))) =ᵐ[volume]
        fun y => u (A.symm ((finSuccEquivProd (d + 1)).symm (α, y)))) at hpall
    dsimp only [α] at hpall
    rw [← hα] at hpall
    obtain ⟨hp, hpg, hpv⟩ := hpall
    obtain ⟨hq, hqg, hqv⟩ :=
      centered_face_with_original_gradient R u hu.weakGrad A c h hp hpg hpv
    exact ⟨hq.restrict (isOpen_coordinateCube h (d + 1)) (subset_univ _), hqg,
      ae_restrict_of_ae hqv⟩
  choose hf hfg hfv using hfaces
  refine ⟨hf, (fun f => ⟨hfg f, hfv f⟩), ?_⟩
  intro i j hij negI negJ s _hs _hsh
  let A := signedPairChart i j negI negJ
  let k : ℤ := if negI then z i else z i + 1
  let l : ℤ := if negJ then z j else z j + 1
  have hα : A c 0 + h =
      (if negI then -(o i + ℓ * (k : ℝ)) else o i + ℓ * (k : ℝ)) := by
    have he := signedPairChart_grid_face_level_zero hij negI negJ o ℓ z
    cases negI
    · simpa only [A, c, h, k, Bool.false_eq_true, ite_false] using he
    · simpa only [A, c, h, k, ite_true] using he
  have hβ : A c 1 + h =
      (if negJ then -(o j + ℓ * (l : ℝ)) else o j + ℓ * (l : ℝ)) := by
    have he := signedPairChart_grid_face_level_one i j negI negJ o ℓ z
    cases negJ
    · simpa only [A, c, h, l, Bool.false_eq_true, ite_false] using he
    · simpa only [A, c, h, l, ite_true] using he
  have H := (hall i j negI negJ k l).2.2
  have Hcenter := incident_trace_recenter_restrict R A c h
    (by simpa only [hα, hβ, R, A, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using H.1)
    (by simpa only [hα, hβ, R, A, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using H.2.1)
    (by simpa only [hα, hβ, R, A, LinearIsometryEquiv.coe_toAffineIsometryEquiv] using H.2.2)
    {w : E | ∀ k, |w k| < s}
  exact ⟨_, rfl, Hcenter⟩


/-- The qualitative positive-mesh face inventory is a projection of the
almost-everywhere primary. No second face construction or sequence is chosen. -/
theorem MemW1pWitness.exists_centered_coordinate_lattice_face_inventory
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
        2 (volume : Measure E'')) atTop (𝓝 0))
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∃ o : Fin (d + 2) → ℝ, (∀ i, 0 < o i ∧ o i < ℓ) ∧
      ∀ z : Fin (d + 2) → ℤ,
      let c : E'' := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      let h := ℓ / 2
      let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
      let Φ : E'' → ℝ := fun x => R (c + x)
      ∃ (_ : ∀ f : Fin (d + 2) × Bool,
        MemW1pWitness 2 (cubeFaceValue h Φ f)
          {y : E' | ∀ k, |y k| < h}),
      ∀ (i j : Fin (d + 2)), i ≠ j → ∀ (negI negJ : Bool)
        (s : ℝ), 0 < s → s < h →
        ∃ τ : E → ℝ,
          τ = (fun w => Φ ((signedPairChart i j negI negJ).symm
            ((finSuccEquivProd (d + 1)).symm (h, (finSuccEquivProd d).symm (h, w))))) ∧
          MemLp τ 2 (volume.restrict {w : E | ∀ k, |w k| < s}) ∧
          Tendsto (fun ε => eLpNorm (fun w : E =>
            Φ ((signedPairChart i j negI negJ).symm ((finSuccEquivProd (d + 1)).symm
              (h, (finSuccEquivProd d).symm (h - ε, w)))) - τ w) 2
            (volume.restrict {w : E | ∀ k, |w k| < s})) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun w : E =>
            Φ ((signedPairChart i j negI negJ).symm (positiveFaceSwap d
              ((finSuccEquivProd (d + 1)).symm
                (h, (finSuccEquivProd d).symm (h - ε, w))))) - τ w) 2
            (volume.restrict {w : E | ∀ k, |w k| < s})) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hoff := hu.ae_centered_coordinate_lattice_face_inventory
    hucpt hv hc hsum hlim hgrad ℓ
  let B : Set (Fin (d + 2) → ℝ) := Set.pi univ (fun _ => Ioo (0 : ℝ) ℓ)
  have hB : volume B ≠ 0 := by
    rw [volume_pi_pi]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.mpr hℓ).ne'
  obtain ⟨o, ho, hall⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hB
    (ae_restrict_of_ae hoff)
  refine ⟨o, (fun i => ho i (mem_univ i)), ?_⟩
  intro z
  obtain ⟨hf, _, htraces⟩ := hall z
  exact ⟨hf, htraces⟩

end DeGiorgi
end


noncomputable section
open Filter MeasureTheory Set
open EuclideanSpace
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 2))

private theorem actual_fixed_face_cost_le_raw
    {u : Bool → E'' → ℝ} (hu : ∀ q, MemW1pWitness 2 (u q) univ)
    (R : Bool → E'' → ℝ) (c : E'') (h a : ℝ) (f : Fin (d + 2) × Bool)
    (hf : ∀ q, MemW1pWitness 2 (cubeFaceValue h (fun x => R q (c + x)) f)
      {y : E' | ∀ k, |y k| < h})
    (hfg : ∀ q,
      (hf q).weakGrad = fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
        ((fixedSignedFaceChart f.1 f.2).symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          ((hu q).weakGrad (c + (fixedSignedFaceChart f.1 f.2).symm
            ((finSuccEquivProd (d + 1)).symm (h, y))))) k.succ))
    (hfv : ∀ q,
      cubeFaceValue h (fun x => R q (c + x)) f =ᵐ[volume.restrict {y : E' | ∀ k, |y k| < h}]
        fun y => u q (c + (fixedSignedFaceChart f.1 f.2).symm
          ((finSuccEquivProd (d + 1)).symm (h, y)))) :
    (∫⁻ y : E' in {y | ∀ k, |y k| < h}, ENNReal.ofReal
      (‖(hf false).weakGrad y‖ ^ 2 + ‖(hf true).weakGrad y‖ ^ 2 +
        a * (cubeFaceValue h (fun x => R false (c + x)) f y -
          cubeFaceValue h (fun x => R true (c + x)) f y) ^ 2)) ≤
    ∫⁻ y : Fin (d + 1) → ℝ, ENNReal.ofReal (
      let x : E'' := WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (d + 2) => ℝ) f.1).symm (c f.1 + (if f.2 then -h else h), y))
      (∑ j ∈ Finset.univ.erase f.1,
        (((hu false).weakGrad x j) ^ 2 + ((hu true).weakGrad x j) ^ 2)) +
        a * (u false x - u true x) ^ 2) := by
  classical
  let F : E'' → ℝ≥0∞ := fun x => ENNReal.ofReal (
    (∑ j ∈ Finset.univ.erase f.1,
      (((hu false).weakGrad x j) ^ 2 + ((hu true).weakGrad x j) ^ 2)) +
      a * (u false x - u true x) ^ 2)
  let J : E' → E'' := fun y => c + (fixedSignedFaceChart f.1 f.2).symm
    ((finSuccEquivProd (d + 1)).symm (h, y))
  calc
    _ = ∫⁻ y : E' in {y | ∀ k, |y k| < h}, F (J y) := by
      apply lintegral_congr_ae
      filter_upwards [hfv false, hfv true] with y hyu hyv
      rw [hyu, hyv, hfg false, hfg true]
      dsimp only
      rw [fixedSignedFaceChart_tangential_norm_sq, fixedSignedFaceChart_tangential_norm_sq]
      simp only [F, J, Finset.sum_add_distrib]
    _ ≤ ∫⁻ y : E', F (J y) := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = _ := lintegral_fixedSignedFaceChart f.1 f.2 c h F

/-- Two prescribed compact H1 graph approximations have one common positive-mesh
grid retaining actual original face values and gradients, common incident traces,
finite raw costs and the exact combined bulk budget. Every fixed face cost is
bounded by its physical unoriented hyperplane cost at this same offset. -/
theorem MemW1pWitness.exists_common_coordinate_lattice_with_tangential_cost
    {u : Bool → E'' → ℝ} (hu : ∀ q, MemW1pWitness 2 (u q) univ)
    (hucpt : ∀ q, HasCompactSupport (u q))
    {v : Bool → ℕ → E'' → ℝ}
    (hv : ∀ q n, ContDiff ℝ (⊤ : ℕ∞) (v q n))
    (hc : ∀ q n, HasCompactSupport (v q n))
    (hsum : ∀ q, (∑' n, eLpNorm (v q (n + 1) - v q n) 2 (volume : Measure E'')) ≠ ∞)
    (hlim : ∀ q, Tendsto (fun n => eLpNorm (v q n - u q) 2 (volume : Measure E''))
      atTop (𝓝 0))
    (hgrad : ∀ q (i : Fin (d + 2)),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v q (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v q n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E'')) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v q n) x (EuclideanSpace.single i 1) - (hu q).weakGrad x i)
        2 (volume : Measure E'')) atTop (𝓝 0))
    {a : ℝ} (ha : 0 ≤ a) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    let cost : Fin (d + 2) → ℝ → ℝ≥0∞ := fun i t =>
      ∫⁻ y : Fin (d + 1) → ℝ, ENNReal.ofReal (
        let x : E'' := WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (d + 2) => ℝ) i).symm (t, y))
        (∑ j ∈ Finset.univ.erase i,
          (((hu false).weakGrad x j) ^ 2 + ((hu true).weakGrad x j) ^ 2)) +
          a * (u false x - u true x) ^ 2)
    ∃ o : Fin (d + 2) → ℝ,
      (∀ i, 0 < o i ∧ o i < ℓ) ∧
      (∀ (i : Fin (d + 2)) (z : ℤ), cost i (o i + ℓ * (z : ℝ)) < ∞) ∧
      (∑ i : Fin (d + 2), ∑' z : ℤ, cost i (o i + ℓ * (z : ℝ))) ≤
        ENNReal.ofReal (((d + 1 : ℕ) : ℝ) *
          ((∫ x : E'', ‖(hu false).weakGrad x‖ ^ 2) +
            ∫ x : E'', ‖(hu true).weakGrad x‖ ^ 2) +
          ((d + 2 : ℕ) : ℝ) * a * ∫ x : E'', (u false x - u true x) ^ 2) /
          ENNReal.ofReal ℓ ∧
      ∀ z : Fin (d + 2) → ℤ,
      let c : E'' := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      let h := ℓ / 2
      let R : Bool → E'' → ℝ := fun q x => limUnder atTop (fun n => v q n x)
      let Φ : Bool → E'' → ℝ := fun q x => R q (c + x)
      ∃ hf : ∀ (q : Bool) (f : Fin (d + 2) × Bool),
        MemW1pWitness 2 (cubeFaceValue h (Φ q) f) {y : E' | ∀ k, |y k| < h},
      (∀ (q : Bool) (f : Fin (d + 2) × Bool),
        let A := fixedSignedFaceChart f.1 f.2
        (hf q f).weakGrad = (fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
          (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
            ((hu q).weakGrad (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))) k.succ)) ∧
        (cubeFaceValue h (Φ q) f =ᵐ[volume.restrict {y : E' | ∀ k, |y k| < h}]
          fun y => u q (c + A.symm ((finSuccEquivProd (d + 1)).symm (h, y))))) ∧
      (∀ f : Fin (d + 2) × Bool,
        (∫⁻ y : E' in {y | ∀ k, |y k| < h}, ENNReal.ofReal
          (‖(hf false f).weakGrad y‖ ^ 2 + ‖(hf true f).weakGrad y‖ ^ 2 +
            a * (cubeFaceValue h (Φ false) f y - cubeFaceValue h (Φ true) f y) ^ 2)) ≤
          cost f.1 (o f.1 + ℓ * ((if f.2 then z f.1 else z f.1 + 1 : ℤ) : ℝ))) ∧
      ∀ (q : Bool) (i j : Fin (d + 2)), i ≠ j → ∀ (negI negJ : Bool)
        (s : ℝ), 0 < s → s < h →
        ∃ τ : E → ℝ,
          τ = (fun w => Φ q ((signedPairChart i j negI negJ).symm
            ((finSuccEquivProd (d + 1)).symm (h, (finSuccEquivProd d).symm (h, w))))) ∧
          MemLp τ 2 (volume.restrict {w : E | ∀ k, |w k| < s}) ∧
          Tendsto (fun ε => eLpNorm (fun w : E =>
            Φ q ((signedPairChart i j negI negJ).symm ((finSuccEquivProd (d + 1)).symm
              (h, (finSuccEquivProd d).symm (h - ε, w)))) - τ w) 2
            (volume.restrict {w : E | ∀ k, |w k| < s})) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun w : E =>
            Φ q ((signedPairChart i j negI negJ).symm (positiveFaceSwap d
              ((finSuccEquivProd (d + 1)).symm
                (h, (finSuccEquivProd d).symm (h - ε, w))))) - τ w) 2
            (volume.restrict {w : E | ∀ k, |w k| < s})) (𝓝[>] 0) (𝓝 0) := by
  classical
  have hgrid := ae_all_iff.mpr (fun q : Bool =>
    (hu q).ae_centered_coordinate_lattice_face_inventory (hucpt q)
      (hv q) (hc q) (hsum q) (hlim q) (hgrad q) ℓ)
  obtain ⟨o, ho, hPo, hfinite, hbound⟩ :=
    (hu false).exists_coordinate_lattice_tangential_cost (hu true) ha hℓ _ hgrid
  refine ⟨o, ho, hfinite, hbound, ?_⟩
  intro z
  let c : E'' := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
  let h := ℓ / 2
  let R : Bool → E'' → ℝ := fun q x => limUnder atTop (fun n => v q n x)
  choose hf hfg htrace using (fun q : Bool => hPo q z)
  refine ⟨hf, hfg, ?_, htrace⟩
  intro f
  have H := actual_fixed_face_cost_le_raw hu R c h a f (fun q => hf q f)
    (fun q => (hfg q f).1) (fun q => (hfg q f).2)
  have hlevel : c f.1 + (if f.2 then -h else h) =
      o f.1 + ℓ * ((if f.2 then z f.1 else z f.1 + 1 : ℤ) : ℝ) := by
    change o f.1 + ℓ * ((z f.1 : ℝ) + 1 / 2) + (if f.2 then -(ℓ / 2) else ℓ / 2) = _
    cases f.2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, Int.cast_add,
      Int.cast_one] <;> ring
  simpa only [hlevel] using H

end DeGiorgi
end


noncomputable section
open MeasureTheory Set EuclideanSpace
open scoped ENNReal

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 2))
local notation "F" => EuclideanSpace ℝ (Fin (d + 1))

/-- A fixed actual H1 grid for two maps has finite-cell cost bounded by twice
its unoriented raw hyperplane sum. The exact original face data, rather than
a whole-plane estimate for each individual face, are the inputs. -/
theorem MemW1pWitness.sum_coordinate_grid_face_cost_le
    {u : Bool → E → ℝ} (hu : ∀ q, MemW1pWitness 2 (u q) univ)
    (R : Bool → E → ℝ) (o : Fin (d + 2) → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (a : ℝ)
    (hf : ∀ (z : Fin (d + 2) → ℤ) (q : Bool) (f : Fin (d + 2) × Bool),
      MemW1pWitness 2 (cubeFaceValue (ℓ / 2)
        (fun x => R q (WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2)) + x)) f)
          {y : F | ∀ k, |y k| < ℓ / 2})
    (hdata : ∀ (z : Fin (d + 2) → ℤ) (q : Bool) (f : Fin (d + 2) × Bool),
      let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      let A := fixedSignedFaceChart f.1 f.2
      (hf z q f).weakGrad = (fun y => WithLp.toLp 2 (fun k : Fin (d + 1) =>
        (A.symm.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
          ((hu q).weakGrad (c + A.symm ((finSuccEquivProd (d + 1)).symm
            (ℓ / 2, y))))) k.succ)) ∧
      (cubeFaceValue (ℓ / 2) (fun x => R q (c + x)) f =ᵐ[
          volume.restrict {y : F | ∀ k, |y k| < ℓ / 2}]
        fun y => u q (c + A.symm ((finSuccEquivProd (d + 1)).symm (ℓ / 2, y)))))
    (Z : Finset (Fin (d + 2) → ℤ)) :
    (∑ z ∈ Z, ∑ i : Fin (d + 2), ∑ neg : Bool,
      let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      ∫⁻ y : F in {y | ∀ k, |y k| < ℓ / 2}, ENNReal.ofReal
        (‖(hf z false (i, neg)).weakGrad y‖ ^ 2 +
          ‖(hf z true (i, neg)).weakGrad y‖ ^ 2 +
          a * (cubeFaceValue (ℓ / 2) (fun x => R false (c + x)) (i, neg) y -
            cubeFaceValue (ℓ / 2) (fun x => R true (c + x)) (i, neg) y) ^ 2)) ≤
      2 * ∑ i : Fin (d + 2), ∑' k : ℤ, ∫⁻ y : Fin (d + 1) → ℝ, ENNReal.ofReal (
        let x : E := WithLp.toLp 2 ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (d + 2) => ℝ) i).symm (o i + ℓ * (k : ℝ), y))
        (∑ j ∈ Finset.univ.erase i,
          (((hu false).weakGrad x j) ^ 2 + ((hu true).weakGrad x j) ^ 2)) +
          a * (u false x - u true x) ^ 2) := by
  classical
  let density : Fin (d + 2) → E → ℝ≥0∞ := fun i x => ENNReal.ofReal (
    (∑ j ∈ Finset.univ.erase i,
      (((hu false).weakGrad x j) ^ 2 + ((hu true).weakGrad x j) ^ 2)) +
      a * (u false x - u true x) ^ 2)
  have heq : (∑ z ∈ Z, ∑ i : Fin (d + 2), ∑ neg : Bool,
      let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
      ∫⁻ y : F in {y | ∀ k, |y k| < ℓ / 2}, ENNReal.ofReal
        (‖(hf z false (i, neg)).weakGrad y‖ ^ 2 +
          ‖(hf z true (i, neg)).weakGrad y‖ ^ 2 +
          a * (cubeFaceValue (ℓ / 2) (fun x => R false (c + x)) (i, neg) y -
            cubeFaceValue (ℓ / 2) (fun x => R true (c + x)) (i, neg) y) ^ 2)) =
      ∑ z ∈ Z, ∑ i : Fin (d + 2), ∑ neg : Bool,
        let c : E := WithLp.toLp 2 (fun k => o k + ℓ * ((z k : ℝ) + 1 / 2))
        ∫⁻ y : F in {y | ∀ k, |y k| < ℓ / 2}, density i
          (c + (fixedSignedFaceChart i neg).symm
            ((finSuccEquivProd (d + 1)).symm (ℓ / 2, y))) := by
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro neg _
    apply lintegral_congr_ae
    filter_upwards [(hdata z false (i, neg)).2, (hdata z true (i, neg)).2] with y hyu hyv
    rw [hyu, hyv, (hdata z false (i, neg)).1, (hdata z true (i, neg)).1]
    dsimp only
    rw [fixedSignedFaceChart_tangential_norm_sq, fixedSignedFaceChart_tangential_norm_sq]
    simp only [density, Finset.sum_add_distrib]
  rw [heq]
  exact sum_setLIntegral_coordinate_grid_faces_le o hℓ Z density

end DeGiorgi
end
