/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Analysis.Sobolev.Euclidean.Mollification
import DifferentialGeometry.Analysis.Integration.Measure.EuclideanCoordinates
import DifferentialGeometry.External.DeGiorgi.SobolevSpace.Witnesses
import HarmonicMaps.MeasureTheory.LpProductFibers
import HarmonicMaps.Analysis.Sobolev.CoordinateSlices

/-!
# The same approximation converges on original Sobolev slices

Almost every literal slice retains the original weak-gradient tails and the
same smooth sequence, with its actual graph convergence and summable increments.
The separate summability endpoint also retains the ambient normal component.

Source: Chapter3 V145, l:minimizing:normal_limits_good_slices and
e:minimizing:good_slice_graph. Incident-edge compatibility remains separate.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))

/-- A fixed smooth compact sequence with summable bulk graph increments has
summable graph increments on almost every literal fiber. No sequence is
selected or replaced, so all other properties remain available to the caller. -/
theorem ae_summable_smooth_slice_graph
    {v : ℕ → E' → ℝ}
    (hv : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n))
    (hc : ∀ n, HasCompactSupport (v n))
    (hsum : (∑' n, eLpNorm (v (n + 1) - v n) 2
      (volume : Measure E')) ≠ ∞)
    (hgrad : ∀ i : Fin (d + 1), (∑' n, eLpNorm (fun x =>
      fderiv ℝ (v (n + 1)) x (EuclideanSpace.single i 1) -
        fderiv ℝ (v n) x (EuclideanSpace.single i 1)) 2
      (volume : Measure E')) ≠ ∞) :
    ∀ᵐ t : ℝ ∂volume,
      ((∀ n, MemLp (fun y : E =>
        v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume) ∧
      (∑' n, eLpNorm (fun y : E =>
        v (n + 1) ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume) ≠ ∞) ∧
      ∀ i : Fin (d + 1),
        (∀ n, MemLp (fun y : E =>
          fderiv ℝ (v n) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
            (EuclideanSpace.single i 1)) 2 volume) ∧
        (∑' n, eLpNorm (fun y : E =>
          fderiv ℝ (v (n + 1)) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
              (EuclideanSpace.single i 1) -
            fderiv ℝ (v n) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
              (EuclideanSpace.single i 1)) 2 volume) ≠ ∞ := by
  have hvm (n : ℕ) : MemLp (v n) 2 (volume : Measure E') :=
    (hv n).continuous.memLp_of_hasCompactSupport (hc n)
  let e := EuclideanSpace.finSuccEquivProd d
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  have hes : MeasurePreserving e.symm
      ((volume : Measure ℝ).prod (volume : Measure E)) volume := he.symm
  let V : ℕ → ℝ × E → ℝ := fun n z => v n (e.symm z)
  have hVm (n : ℕ) : MemLp (V n) 2
      ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (hvm n).comp_measurePreserving hes
  have hVsum : (∑' n, eLpNorm (V (n + 1) - V n) 2
      ((volume : Measure ℝ).prod (volume : Measure E))) ≠ ∞ := by
    have hnorm (n : ℕ) : eLpNorm (V (n + 1) - V n) 2
        ((volume : Measure ℝ).prod (volume : Measure E)) =
        eLpNorm (v (n + 1) - v n) 2 (volume : Measure E') :=
      eLpNorm_comp_measurePreserving
        ((hvm (n + 1)).sub (hvm n)).aestronglyMeasurable hes
    simpa only [hnorm] using hsum
  have hVfiber := ae_summable_eLpNorm_sub_prodMk_left
    (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by norm_num) hVm hVsum
  let G : Fin (d + 1) → ℕ → E' → ℝ := fun i n x =>
    fderiv ℝ (v n) x (EuclideanSpace.single i 1)
  have hGm (i : Fin (d + 1)) (n : ℕ) : MemLp (G i n) 2
      (volume : Measure E') := by
    have hcont : Continuous (G i n) :=
      ((hv n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport ((hc n).fderiv_apply (𝕜 := ℝ) _)
  have hGfiber (i : Fin (d + 1)) : ∀ᵐ t : ℝ ∂volume,
      (∀ n, MemLp (fun y : E => G i n (e.symm (t, y))) 2 volume) ∧
      (∑' n, eLpNorm (fun y : E =>
        G i (n + 1) (e.symm (t, y)) - G i n (e.symm (t, y))) 2 volume) ≠ ∞ := by
    let PG : ℕ → ℝ × E → ℝ := fun n z => G i n (e.symm z)
    have hPG (n : ℕ) : MemLp (PG n) 2
        ((volume : Measure ℝ).prod (volume : Measure E)) :=
      (hGm i n).comp_measurePreserving hes
    have hsumG : (∑' n, eLpNorm (PG (n + 1) - PG n) 2
        ((volume : Measure ℝ).prod (volume : Measure E))) ≠ ∞ := by
      have hnorm (n : ℕ) : eLpNorm (PG (n + 1) - PG n) 2
          ((volume : Measure ℝ).prod (volume : Measure E)) =
          eLpNorm (fun x : E' => G i (n + 1) x - G i n x) 2
            (volume : Measure E') := by
        have hfun : (PG (n + 1) - PG n) =
            (fun x : E' => G i (n + 1) x - G i n x) ∘ e.symm := by
          funext z
          rfl
        rw [hfun]
        have hmeas : AEStronglyMeasurable
            (fun x : E' => G i (n + 1) x - G i n x) (volume : Measure E') := by
          simpa only [Pi.sub_def] using
            ((hGm i (n + 1)).sub (hGm i n)).aestronglyMeasurable
        exact eLpNorm_comp_measurePreserving (p := 2)
          (μ := (volume : Measure ℝ).prod (volume : Measure E))
          (ν := (volume : Measure E')) hmeas hes
      have hraw : (∑' n, eLpNorm (fun x : E' => G i (n + 1) x - G i n x) 2
          (volume : Measure E')) ≠ ∞ := by
        simpa only [G] using hgrad i
      simpa only [hnorm] using hraw
    exact ae_summable_eLpNorm_sub_prodMk_left
      (A := ℝ) (B := E) («E» := ℝ) (μ := (volume : Measure ℝ))
      (ν := (volume : Measure E)) (p := 2) (f := PG)
      (by norm_num) (by norm_num) hPG hsumG
  filter_upwards [hVfiber, ae_all_iff.mpr hGfiber] with t hvt hgt
  exact ⟨hvt, hgt⟩

end DeGiorgi
end

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace DeGiorgi

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "E'" => EuclideanSpace ℝ (Fin (d + 1))

private theorem ae_summable_convergent_split_slices
    {f : ℕ → E' → ℝ} {u : E' → ℝ}
    (hf : ∀ n, MemLp (f n) 2 (volume : Measure E'))
    (hu : MemLp u 2 (volume : Measure E'))
    (hsum : (∑' n, eLpNorm (f (n + 1) - f n) 2 (volume : Measure E')) ≠ ∞)
    (hlim : Tendsto (fun n => eLpNorm (f n - u) 2 (volume : Measure E'))
      atTop (𝓝 0)) :
    ∀ᵐ t : ℝ ∂volume,
      (∑' n, eLpNorm (fun y : E =>
        f (n + 1) ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
          f n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume) ≠ ∞ ∧
      Tendsto (fun n => eLpNorm (fun y : E =>
        f n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
          u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume)
        atTop (𝓝 0) ∧
      ((fun y : E => limUnder atTop (fun n =>
        f n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) =ᵐ[volume]
        fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) := by
  let e := EuclideanSpace.finSuccEquivProd d
  let μ : Measure (ℝ × E) := (volume : Measure ℝ).prod (volume : Measure E)
  have he : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume μ :=
    EuclideanSpace.measurePreserving_finSuccEquivProd d
  have hes : MeasurePreserving e.symm μ volume := he.symm
  let F : ℕ → ℝ × E → ℝ := fun n z => f n (e.symm z)
  let U : ℝ × E → ℝ := fun z => u (e.symm z)
  have hFm (n : ℕ) : MemLp (F n) 2 μ := (hf n).comp_measurePreserving hes
  have hUm : MemLp U 2 μ := hu.comp_measurePreserving hes
  have hnorm (a b : E' → ℝ) (ha : MemLp a 2 (volume : Measure E'))
      (hb : MemLp b 2 (volume : Measure E')) :
      eLpNorm (fun z : ℝ × E => a (e.symm z) - b (e.symm z)) 2 μ =
        eLpNorm (a - b) 2 (volume : Measure E') :=
    eLpNorm_comp_measurePreserving (ha.sub hb).aestronglyMeasurable hes
  have hFsum : (∑' n, eLpNorm (F (n + 1) - F n) 2 μ) ≠ ∞ := by
    have hn (n : ℕ) : eLpNorm (F (n + 1) - F n) 2 μ =
        eLpNorm (f (n + 1) - f n) 2 (volume : Measure E') :=
      hnorm _ _ (hf (n + 1)) (hf n)
    simpa only [hn] using hsum
  have hFlim : Tendsto (fun n => eLpNorm (F n - U) 2 μ) atTop (𝓝 0) := by
    have hn (n : ℕ) : eLpNorm (F n - U) 2 μ =
        eLpNorm (f n - u) 2 (volume : Measure E') := hnorm _ _ (hf n) hu
    simpa only [hn] using hlim
  have hmain := ae_tendsto_eLpNorm_sub_prodMk_left_of_summable
    (A := ℝ) (B := E) («E» := ℝ) (μ := (volume : Measure ℝ))
    (ν := (volume : Measure E)) (p := 2) (f := F) (u := U)
    (by norm_num) (by norm_num) hFm hUm hFsum hFlim
  filter_upwards [hmain] with t ht
  exact ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1⟩

/-- A fixed smooth compact sequence with summable tangential bulk graph
increments and convergence to the original H1 graph converges on almost every
literal first-coordinate slice. The returned witnesses retain exactly the
original gradient tails, for both the original map and every fixed approximant.
Only tangential bulk components are needed for this slice-graph conclusion. -/
theorem MemW1pWitness.ae_exists_slice_graph_convergence_of_summable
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
    ∀ᵐ t : ℝ ∂volume,
      ∃ hs : MemW1pWitness 2
          (fun y : E => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) univ,
      ∃ V : ∀ n, MemW1pWitness 2
          (fun y : E => v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) univ,
        hs.weakGrad = (fun y => WithLp.toLp 2 (fun i : Fin d =>
          hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) i.succ)) ∧
        (∀ n, (V n).weakGrad = fun y => WithLp.toLp 2 (fun i : Fin d =>
          fderiv ℝ (v n) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
            (EuclideanSpace.single i.succ 1))) ∧
        (∑' n, eLpNorm (fun y : E =>
          v (n + 1) ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
            v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume) ≠ ∞ ∧
        Tendsto (fun n => eLpNorm (fun y : E =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) -
            u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) 2 volume)
          atTop (𝓝 0) ∧
        ((fun y : E => limUnder atTop (fun n =>
          v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y)))) =ᵐ[volume]
          fun y => u ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) ∧
        ∀ i : Fin d,
          ((∑' n, eLpNorm (fun y => (V (n + 1)).weakGrad y i -
            (V n).weakGrad y i) 2 volume) ≠ ∞) ∧
          Tendsto (fun n => eLpNorm (fun y => (V n).weakGrad y i - hs.weakGrad y i)
            2 volume) atTop (𝓝 0) := by
  classical
  have hum : MemLp u 2 (volume : Measure E') := by
    simpa only [Measure.restrict_univ] using hu.memLp
  have hvm (n : ℕ) : MemLp (v n) 2 (volume : Measure E') :=
    (hv n).continuous.memLp_of_hasCompactSupport (hc n)
  have hvalues := ae_summable_convergent_split_slices hvm hum hsum hlim
  let G : Fin d → ℕ → E' → ℝ := fun i n x =>
    fderiv ℝ (v n) x (EuclideanSpace.single i.succ 1)
  have hGm (i : Fin d) (n : ℕ) : MemLp (G i n) 2 (volume : Measure E') := by
    have hcont : Continuous (G i n) :=
      ((hv n).continuous_fderiv (by simp)).clm_apply continuous_const
    exact hcont.memLp_of_hasCompactSupport ((hc n).fderiv_apply (𝕜 := ℝ) _)
  have hug (i : Fin d) : MemLp (fun x : E' => hu.weakGrad x i.succ) 2 volume := by
    simpa only [Measure.restrict_univ] using hu.weakGrad_component_memLp i.succ
  have hGslices (i : Fin d) := ae_summable_convergent_split_slices
    (hGm i) (hug i) (hgrad i).1 (hgrad i).2
  have hvs (n : ℕ) : ∀ᵐ t : ℝ ∂volume,
      ∃ hn : MemW1pWitness 2
          (fun y : E => v n ((EuclideanSpace.finSuccEquivProd d).symm (t, y))) univ,
        hn.weakGrad = fun y => WithLp.toLp 2 (fun i : Fin d =>
          fderiv ℝ (v n) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
            (EuclideanSpace.single i.succ 1)) := by
    let hwn : MemW1pWitness 2 (v n) univ :=
      MemW1pWitness.ofContDiffHasCompactSupport (hv n) (hc n)
    exact hwn.ae_exists_slice_of_hasCompactSupport (hc n)
  filter_upwards [hu.ae_exists_slice_of_hasCompactSupport hucpt,
    ae_all_iff.mpr hvs, hvalues, ae_all_iff.mpr hGslices] with t hut hvt hval hgt
  obtain ⟨hs, hsg⟩ := hut
  choose V hV using hvt
  refine ⟨hs, V, hsg, hV, hval.1, hval.2.1, hval.2.2, ?_⟩
  intro i
  have hVi (n : ℕ) (y : E) : (V n).weakGrad y i =
      fderiv ℝ (v n) ((EuclideanSpace.finSuccEquivProd d).symm (t, y))
        (EuclideanSpace.single i.succ 1) := by
    rw [hV n]
  have hsi (y : E) : hs.weakGrad y i =
      hu.weakGrad ((EuclideanSpace.finSuccEquivProd d).symm (t, y)) i.succ := by
    rw [hsg]
  constructor
  · simpa only [hVi] using (hgt i).1
  · simpa only [hVi, hsi] using (hgt i).2.1

end DeGiorgi
end
