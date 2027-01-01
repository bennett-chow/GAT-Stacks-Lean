/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.CoordinateFrames
import RicciFlow.MeasureTheory.AELipschitzRepresentative
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Recovering a Lipschitz representative from almost every parallel coordinate line -/
noncomputable section
open WithLp MeasureTheory Filter
open scoped NNReal ENNReal
namespace RicciFlow.Analysis.Euclidean
variable {n : ℕ}
private abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Insert a longitudinal parameter into the transverse coordinates. -/
def atCoordinate (i : Fin (n + 1)) (z : E n) (v : ℝ) : E (n + 1) :=
  toLp 2 (i.insertNth v (fun a => z a))

@[simp] theorem atCoordinate_same (i : Fin (n + 1)) (z : E n) (v : ℝ) :
    atCoordinate i z v i = v := i.insertNth_apply_same (α := fun _ => ℝ) v (fun a => z a)

@[simp] theorem atCoordinate_succAbove (i : Fin (n + 1)) (z : E n) (v : ℝ) (j : Fin n) :
    atCoordinate i z v (i.succAbove j) = z j :=
  i.insertNth_apply_succAbove (α := fun _ => ℝ) v (fun a => z a) j

/-- The common transverse coordinates of a staircase edge and its two longitudinal coordinates. -/
def lineProjection (i : Fin (n + 1)) : (E (n + 1) × E (n + 1)) →ₗ[ℝ] ((E n × ℝ) × ℝ) where
  toFun p := ((toLp 2 (fun a => splice i.val p.1 p.2 (i.succAbove a)), p.1 i), p.2 i)
  map_add' p q := by
    refine Prod.ext ?_ rfl
    refine Prod.ext ?_ rfl
    apply PiLp.ext
    intro j
    by_cases hj : j.castSucc < i <;> simp [splice,hj]
  map_smul' r p := by
    refine Prod.ext ?_ rfl
    refine Prod.ext ?_ rfl
    apply PiLp.ext
    intro j
    by_cases hj : j.castSucc < i <;> simp [splice,hj]

theorem lineProjection_surjective (i : Fin (n + 1)) : Function.Surjective (lineProjection i) := by
  rintro ⟨⟨z,l⟩,r⟩
  refine ⟨(atCoordinate i z l,atCoordinate i z r), Prod.ext (Prod.ext ?_ (atCoordinate_same ..))
    (atCoordinate_same ..)⟩
  apply PiLp.ext
  intro a
  change (if _ then atCoordinate i z r (i.succAbove a) else atCoordinate i z l (i.succAbove a)) = _
  simp

theorem atCoordinate_lineProjection (i : Fin (n + 1)) (p : E (n + 1) × E (n + 1)) :
    atCoordinate i (lineProjection i p).1.1 (lineProjection i p).1.2 = splice i.val p.1 p.2 ∧
    atCoordinate i (lineProjection i p).1.1 (lineProjection i p).2 =
      splice (i.val + 1) p.1 p.2 := by
  constructor <;> apply PiLp.ext <;> intro j <;>
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨a,rfl⟩
  · simp [splice,lineProjection]
  · rw [atCoordinate_succAbove]
    rfl
  · simp [splice,lineProjection]
  · rw [atCoordinate_succAbove]
    have hn : (i.succAbove a).val ≠ i.val := fun h => i.succAbove_ne a (Fin.ext h)
    change (if (i.succAbove a).val < i.val then _ else _) =
      (if (i.succAbove a).val < i.val + 1 then _ else _)
    by_cases h : (i.succAbove a).val < i.val
    · simp only [ite_eq_left h,ite_eq_left (show (i.succAbove a).val < i.val + 1 by omega)]
    · simp only [ite_eq_right h,ite_eq_right (show ¬ (i.succAbove a).val < i.val + 1 by omega)]

/-- An almost-everywhere bound on pairs on almost every line in each of the coordinate
directions gives a genuine globally Lipschitz representative. The dimension factor
comes from joining a pair of points one coordinate at a time. -/
theorem exists_lipschitz_of_coordinate_lines (f : E (n + 1) → ℝ) {K : ℝ≥0}
    (h : ∀ i : Fin (n + 1), ∀ᵐ p : (E n × ℝ) × ℝ ∂(volume.prod volume).prod volume,
      dist (f (atCoordinate i p.1.1 p.1.2)) (f (atCoordinate i p.1.1 p.2)) ≤ K * dist p.1.2 p.2) :
    ∃ g : E (n + 1) → ℝ, LipschitzWith ((n + 1 : ℕ) * K) g ∧ g =ᵐ[volume] f := by
  let μ : Measure (E (n + 1) × E (n + 1)) := volume.prod volume
  let ν : Measure ((E n × ℝ) × ℝ) := (volume.prod volume).prod volume
  let : (volume : Measure ℝ).IsAddHaarMeasure := inferInstance
  let : (volume.prod (volume : Measure ℝ) : Measure (E n × ℝ)).IsAddHaarMeasure := inferInstance
  let : ν.IsAddHaarMeasure := by dsimp only [ν]; infer_instance
  let : μ.IsAddHaarMeasure := by dsimp [μ]; infer_instance
  have edge (i : Fin (n + 1)) : ∀ᵐ p ∂μ,
      dist (f (splice i.val p.1 p.2)) (f (splice (i.val+1) p.1 p.2)) ≤ K * dist p.1 p.2 := by
    let L := lineProjection i
    obtain ⟨c,_,hc⟩ := L.exists_map_addHaar_eq_smul_addHaar μ ν (lineProjection_surjective i)
    have hq : Measure.QuasiMeasurePreserving L μ ν :=
      ⟨L.continuous_of_finiteDimensional.measurable, hc ▸ Measure.smul_absolutelyContinuous⟩
    filter_upwards [hq.tendsto_ae (h i)] with p hp
    have he := atCoordinate_lineProjection i p
    change dist (f (atCoordinate i _ _)) (f (atCoordinate i _ _)) ≤ _ at hp
    rw [he.1,he.2] at hp
    apply hp.trans (mul_le_mul_of_nonneg_left _ K.coe_nonneg)
    change dist (p.1 i) (p.2 i) ≤ dist p.1 p.2
    simp only [dist_eq_norm]
    exact PiLp.norm_apply_le (p.1 - p.2) i
  apply volume.exists_lipschitz_representative_of_ae_dist
  apply Measure.ae_ae_of_ae_prod (p := fun p : E (n + 1) × E (n + 1) =>
    dist (f p.1) (f p.2) ≤ ((↑(n + 1) * K : ℝ≥0) : ℝ) * dist p.1 p.2)
  filter_upwards [ae_all_iff.mpr edge] with p hp
  have bound (k : ℕ) (hk : k ≤ n + 1) :
      dist (f p.1) (f (splice k p.1 p.2)) ≤ k * (K * dist p.1 p.2) := by
    induction k with
    | zero => simp [splice_zero]
    | succ k ih =>
      have hstep := hp (⟨k, by omega⟩ : Fin (n + 1))
      exact (dist_triangle _ (f (splice k p.1 p.2)) _).trans
        ((add_le_add (ih (by omega)) hstep).trans_eq (by push_cast; ring))
  simpa only [splice_full,NNReal.coe_mul,NNReal.coe_natCast,mul_assoc] using
    bound (n+1) le_rfl

end RicciFlow.Analysis.Euclidean
