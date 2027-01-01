/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IncidentTraces
import HarmonicMaps.Geometry.CubicalFaces

/-!
# Common original traces in the actual signed pair frame

The literal translated inverse signedPairChart derives the graph of the same
sequence and returns both actual adjoint face gradients and common inward
limits at arbitrary real good levels. Distinct requested physical directions
use distinct indices; the chart identities themselves allow coincident indices.
No center-dependent good-grid selection is asserted.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin (d + 2))

/-- Original graph convergence and summable increments pass to the SAME map
and approximation in every actual translated inverse signed-pair frame. -/
theorem MemW1pWitness.summable_graph_comp_translated_signedPair
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ)
    {v : ℕ → E → ℝ} (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E)) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin (d + 2),
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E)) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume : Measure E)) atTop (𝓝 0))
    (i j : Fin (d + 2)) (negI negJ : Bool) (b : E) :
    let e := (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ E b)
    let U := hu.compAffineIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
    let z : ℕ → E → ℝ := fun n x => v n (e x)
    (∑' n, eLpNorm (z (n + 1) - z n) 2 (volume : Measure E)) ≠ ∞ ∧
      Tendsto (fun n => eLpNorm (fun x => z n x - u (e x)) 2
        (volume : Measure E)) atTop (𝓝 0) ∧
      ∀ i : Fin (d + 2),
        ((∑' n, eLpNorm (fun x =>
          fderiv ℝ (z (n + 1)) x (EuclideanSpace.single i 1) -
            fderiv ℝ (z n) x (EuclideanSpace.single i 1)) 2
          (volume : Measure E)) ≠ ∞) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (z n) x (EuclideanSpace.single i 1) - U.weakGrad x i)
          2 (volume : Measure E)) atTop (𝓝 0) := by
  let e := (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ E b)
  let σ := (Equiv.swap i 0).trans (Equiv.swap ((Equiv.swap i 0) j) 1)
  let neg : Fin (d + 2) → Bool := fun k =>
    if k = 0 then negI else if k = 1 then negJ else false
  exact hu.summable_graph_comp_signedAffine hv hsum hlim hgrad e σ.symm neg
    (fun k => EuclideanSpace.translated_signedPairChart_symm_single i j negI negJ b k)

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))
local notation "E''" => EuclideanSpace ℝ (Fin (d + 1 + 1))

/-- The actual translated inverse signed-pair chart carries both original H1
faces and their SAME literal common trace, on full-measure sets chosen before
arbitrary real levels. Both stored gradients are displayed in terms of the
original hu.weakGrad and the actual chart adjoints. No transformed graph,
compatibility, or target-membership premise is supplied. -/
theorem MemW1pWitness.exists_full_measure_faces_translated_signed_incident_trace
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
    (i j : Fin (d + 2)) (negI negJ : Bool) (c : E'') :
    let A := (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ E'' c)
    let L := A.toContinuousAffineEquiv.toContinuousAffineMap.contLinear
    let e := EuclideanSpace.positiveFaceSwap d
    let R : E'' → ℝ := fun x => limUnder atTop (fun n => v n x)
    ∃ G₁ G₂ : Set ℝ,
      (∀ᵐ a : ℝ ∂volume, a ∈ G₁) ∧ (∀ᵐ b : ℝ ∂volume, b ∈ G₂) ∧
      (∀ a ∈ G₁, ∃ ha : MemW1pWitness 2
          (fun y : E' => R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y)))) univ,
        ha.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          (L.adjoint (hu.weakGrad
            (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))))) i.succ)) ∧
        ((fun y : E' => R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))))
          =ᵐ[volume] fun y => u (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (a, y))))) ∧
      (∀ b ∈ G₂, ∃ hb : MemW1pWitness 2
          (fun y : E' => R (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y)))))
          univ,
        hb.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin (d + 1) =>
          (e.toContinuousLinearEquiv.toContinuousLinearMap.adjoint
            (L.adjoint (hu.weakGrad
              (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y)))))))
              i.succ)) ∧
        ((fun y : E' => R (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y)))))
          =ᵐ[volume] fun y => u (A (e ((EuclideanSpace.finSuccEquivProd (d + 1)).symm (b, y)))))) ∧
      ∀ a ∈ G₁, ∀ b ∈ G₂,
        let τ : E → ℝ := fun z => R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
          (a, (EuclideanSpace.finSuccEquivProd d).symm (b, z))))
        MemLp τ 2 volume ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a, (EuclideanSpace.finSuccEquivProd d).symm (b - ε, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε => eLpNorm (fun z : E =>
            R (A ((EuclideanSpace.finSuccEquivProd (d + 1)).symm
              (a - ε, (EuclideanSpace.finSuccEquivProd d).symm (b, z)))) - τ z) 2 volume)
            (𝓝[>] 0) (𝓝 0) := by
  let A := (EuclideanSpace.signedPairChart i j negI negJ).symm.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ E'' c)
  let U : MemW1pWitness 2 (fun x : E'' => u (A x)) univ :=
    hu.compAffineIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) A
  let z : ℕ → E'' → ℝ := fun n x => v n (A x)
  have hz (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (z n) :=
    (hv n).comp A.toContinuousAffineEquiv.toContinuousAffineMap.contDiff
  have hzc (n : ℕ) : HasCompactSupport (z n) := (hc n).comp_homeomorph A.toHomeomorph
  have huc : HasCompactSupport (fun x : E'' => u (A x)) :=
    hucpt.comp_homeomorph A.toHomeomorph
  obtain ⟨hsumZ, hlimZ, hgradZ⟩ :=
    hu.summable_graph_comp_translated_signedPair hv hsum hlim hgrad i j negI negJ c
  have h := U.exists_full_measure_faces_common_incident_trace huc hz hzc hsumZ hlimZ hgradZ
  simpa only [U, MemW1pWitness.compAffineIsometryEquiv_weakGrad] using h

end DeGiorgi
end
