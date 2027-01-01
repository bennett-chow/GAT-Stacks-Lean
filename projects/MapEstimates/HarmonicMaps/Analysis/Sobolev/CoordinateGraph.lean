/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.LinearIsometryPullback
import HarmonicMaps.Analysis.Calculus.CoordinateSlices
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The same Sobolev graph under signed affine coordinates

The stored adjoint gradient and ordinary derivative have the same actual sign.
Volume preservation transports all value and gradient error and increment
norms exactly. No transformed graph hypothesis or new sequence is supplied.
-/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- An affine pullback's stored coordinate gradient has the same actual sign
as the ordinary coordinate differential. The source set and exponent are arbitrary. -/
theorem MemW1pWitness.compAffineIsometryEquiv_weakGrad_signed
    {p : ℝ≥0∞} {Ω : Set E} {u : E → ℝ} (hu : MemW1pWitness p u Ω)
    (hp : 1 ≤ p) (e : E ≃ᵃⁱ[ℝ] E) {i j : Fin m} (neg : Bool)
    (he : e.linearIsometryEquiv (EuclideanSpace.single i 1) =
      if neg then -EuclideanSpace.single j 1 else EuclideanSpace.single j 1)
    (x : E) :
    (hu.compAffineIsometryEquiv hp e).weakGrad x i =
      if neg then -hu.weakGrad (e x) j else hu.weakGrad (e x) j := by
  let L := e.toContinuousAffineEquiv.toContinuousAffineMap.contLinear
  have hL : L (EuclideanSpace.single i 1) =
      if neg then -EuclideanSpace.single j 1 else EuclideanSpace.single j 1 := he
  have h := L.adjoint_inner_right (EuclideanSpace.single i 1) (hu.weakGrad (e x))
  rw [hL] at h
  change (L.adjoint (hu.weakGrad (e x))) i = _
  cases neg <;> simpa [EuclideanSpace.inner_single_left] using h

/-- A signed affine coordinate frame transports the SAME approximation and
original weak gradient. All L2 graph norms are transported exactly, so the
original summability and convergence suffice. Dimension zero is included. -/
theorem MemW1pWitness.summable_graph_comp_signedAffine
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ)
    {v : ℕ → E → ℝ} (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E)) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin m,
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E)) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume : Measure E)) atTop (𝓝 0))
    (e : E ≃ᵃⁱ[ℝ] E) (σ : Fin m → Fin m) (neg : Fin m → Bool)
    (he : ∀ i, e.linearIsometryEquiv (EuclideanSpace.single i 1) =
      if neg i then -EuclideanSpace.single (σ i) 1 else EuclideanSpace.single (σ i) 1) :
    let U := hu.compAffineIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
    let z : ℕ → E → ℝ := fun n x => v n (e x)
    (∑' n, eLpNorm (z (n + 1) - z n) 2 (volume : Measure E)) ≠ ∞ ∧
      Tendsto (fun n => eLpNorm (fun x => z n x - u (e x)) 2
        (volume : Measure E)) atTop (𝓝 0) ∧
      ∀ i : Fin m,
        ((∑' n, eLpNorm (fun x =>
          fderiv ℝ (z (n + 1)) x (EuclideanSpace.single i 1) -
            fderiv ℝ (z n) x (EuclideanSpace.single i 1)) 2
          (volume : Measure E)) ≠ ∞) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (z n) x (EuclideanSpace.single i 1) - U.weakGrad x i)
          2 (volume : Measure E)) atTop (𝓝 0) := by
  let U := hu.compAffineIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
  let z : ℕ → E → ℝ := fun n x => v n (e x)
  change (∑' n, eLpNorm (z (n + 1) - z n) 2 (volume : Measure E)) ≠ ∞ ∧
    Tendsto (fun n => eLpNorm (fun x => z n x - u (e x)) 2
      (volume : Measure E)) atTop (𝓝 0) ∧
    ∀ i : Fin m,
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (z (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (z n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E)) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (z n) x (EuclideanSpace.single i 1) - U.weakGrad x i)
        2 (volume : Measure E)) atTop (𝓝 0)
  have hD (n : ℕ) (x : E) (i : Fin m) :
      fderiv ℝ (z n) x (EuclideanSpace.single i 1) =
        if neg i then -fderiv ℝ (v n) (e x) (EuclideanSpace.single (σ i) 1)
        else fderiv ℝ (v n) (e x) (EuclideanSpace.single (σ i) 1) :=
    EuclideanSpace.fderiv_comp_affineIsometry_single e (neg i) (he i)
      ((hv n).differentiable (by simp) _)
  have hG (x : E) (i : Fin m) : U.weakGrad x i =
      if neg i then -hu.weakGrad (e x) (σ i) else hu.weakGrad (e x) (σ i) :=
    hu.compAffineIsometryEquiv_weakGrad_signed (by norm_num) e (neg i) (he i) x
  have hnorm {f g : E → ℝ} (hf : AEStronglyMeasurable f (volume : Measure E))
      (hg : AEStronglyMeasurable g (volume : Measure E)) :
      eLpNorm (fun x => f (e x) - g (e x)) 2 (volume : Measure E) =
        eLpNorm (f - g) 2 (volume : Measure E) :=
    eLpNorm_comp_measurePreserving (hf.sub hg) e.measurePreserving
  have hsigned {f g : E → ℝ} (hf : AEStronglyMeasurable f (volume : Measure E))
      (hg : AEStronglyMeasurable g (volume : Measure E)) (b : Bool) :
      eLpNorm (fun x => (if b then -f (e x) else f (e x)) -
        (if b then -g (e x) else g (e x))) 2 (volume : Measure E) =
        eLpNorm (f - g) 2 (volume : Measure E) := by
    cases b
    · exact hnorm hf hg
    · change eLpNorm (fun x => -f (e x) - -g (e x)) 2 volume = _
      have heq : (fun x => -f (e x) - -g (e x)) =
          -(fun x => f (e x) - g (e x)) := by
        funext x
        simp only [Pi.neg_apply, neg_sub_neg, neg_sub]
      rw [heq, eLpNorm_neg]
      exact hnorm hf hg
  have hvm (n : ℕ) : AEStronglyMeasurable (v n) (volume : Measure E) :=
    (hv n).continuous.aestronglyMeasurable
  have hum : AEStronglyMeasurable u (volume : Measure E) := by
    simpa only [Measure.restrict_univ] using hu.memLp.aestronglyMeasurable
  have hinc (n : ℕ) : eLpNorm (z (n + 1) - z n) 2 (volume : Measure E) =
      eLpNorm (v (n + 1) - v n) 2 (volume : Measure E) :=
    hnorm (hvm (n + 1)) (hvm n)
  have hvalue (n : ℕ) : eLpNorm (fun x => z n x - u (e x)) 2
      (volume : Measure E) = eLpNorm (v n - u) 2 (volume : Measure E) :=
    hnorm (hvm n) hum
  refine ⟨by simpa only [hinc] using hsum, by simpa only [hvalue] using hlim, ?_⟩
  intro i
  have hDm (n : ℕ) : AEStronglyMeasurable (fun x : E =>
      fderiv ℝ (v n) x (EuclideanSpace.single (σ i) 1)) volume :=
    (((hv n).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (fun x : E => hu.weakGrad x (σ i)) volume := by
    simpa only [Measure.restrict_univ] using
      (hu.weakGrad_component_memLp (σ i)).aestronglyMeasurable
  have hdinc (n : ℕ) : eLpNorm (fun x : E =>
      fderiv ℝ (z (n + 1)) x (EuclideanSpace.single i 1) -
        fderiv ℝ (z n) x (EuclideanSpace.single i 1)) 2 volume =
      eLpNorm (fun x : E =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single (σ i) 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single (σ i) 1)) 2 volume := by
    simp_rw [hD]
    exact hsigned (hDm (n + 1)) (hDm n) (neg i)
  have hdvalue (n : ℕ) : eLpNorm (fun x : E =>
      fderiv ℝ (z n) x (EuclideanSpace.single i 1) - U.weakGrad x i) 2 volume =
      eLpNorm (fun x : E =>
        fderiv ℝ (v n) x (EuclideanSpace.single (σ i) 1) - hu.weakGrad x (σ i))
        2 volume := by
    simp_rw [hD, hG]
    exact hsigned (hDm n) hGm (neg i)
  exact ⟨by simpa only [hdinc] using (hgrad (σ i)).1,
    by simpa only [hdvalue] using (hgrad (σ i)).2⟩

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {m : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- The actual isometric pullback witness and the SAME composed sequence retain
all summable graph increments and strong original-gradient convergence. The
index permutation is derived from the adjoint gradient and ordinary chain
rule, and every norm transport is exact. This includes dimension zero. -/
theorem MemW1pWitness.summable_graph_comp_coordinatePerm
    {u : E → ℝ} (hu : MemW1pWitness 2 u univ)
    {v : ℕ → E → ℝ} (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2 (volume : Measure E)) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (v n - u) 2 (volume : Measure E))
      atTop (𝓝 0))
    (hgrad : ∀ i : Fin m,
      ((∑' n, eLpNorm (fun x =>
        fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
          fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
        (volume : Measure E)) ≠ ∞) ∧
      Tendsto (fun n => eLpNorm (fun x =>
        fderiv ℝ (v n) x (EuclideanSpace.single i 1) - hu.weakGrad x i)
        2 (volume : Measure E)) atTop (𝓝 0))
    (σ : Equiv.Perm (Fin m)) :
    let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ
    let U := hu.compLinearIsometryEquiv (by norm_num : (1 : ℝ≥0∞) ≤ 2) e
    let z : ℕ → E → ℝ := fun n x => v n (e x)
    (∑' n, eLpNorm (z (n + 1) - z n) 2 (volume : Measure E)) ≠ ∞ ∧
      Tendsto (fun n => eLpNorm (fun x => z n x - u (e x)) 2
        (volume : Measure E)) atTop (𝓝 0) ∧
      ∀ i : Fin m,
        ((∑' n, eLpNorm (fun x =>
          fderiv ℝ (z (n + 1)) x (EuclideanSpace.single i 1) -
            fderiv ℝ (z n) x (EuclideanSpace.single i 1)) 2
          (volume : Measure E)) ≠ ∞) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          fderiv ℝ (z n) x (EuclideanSpace.single i 1) - U.weakGrad x i)
          2 (volume : Measure E)) atTop (𝓝 0) := by
  exact hu.summable_graph_comp_signedAffine hv hsum hlim hgrad
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ).toAffineIsometryEquiv σ
    (fun _ => false) (fun i => by
      simpa only [Bool.false_eq_true, ↓reduceIte,
        LinearIsometryEquiv.toAffineIsometryEquiv_linearIsometryEquiv] using
        EuclideanSpace.piLpCongrLeft_single σ i (1 : ℝ))

end DeGiorgi
end
