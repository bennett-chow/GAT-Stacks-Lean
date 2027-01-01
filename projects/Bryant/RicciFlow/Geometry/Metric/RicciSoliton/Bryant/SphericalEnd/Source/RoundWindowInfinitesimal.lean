/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.MeasuredRoundZoom
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.NestedPhysicalRows
import RicciFlow.Bamler.MetricFlow.TangentFlowConvergence
import RicciFlow.MeasureTheory.Measure.RealAffinePreimage

/-! # Euclidean infinitesimal tangents at the future boundary of a round time window -/
noncomputable section
open Set Filter Topology Metric MeasureTheory Bamler DifferentialGeometry Manifold
open Bamler.MetricFlow Bamler.MetricFlowPair
open scoped ENNReal Topology NNReal
universe u
namespace BryantBlueprint.SphericalEnd

private theorem ae_affine_window_zoom {P : ℝ → Prop} (h : ∀ᵐ t : ℝ, P t) (b : ℝ)
    (k : ℕ → ℝ≥0) [∀ n, NeZero (k n)] :
    ∀ᵐ t : ℝ, ∀ n, P (b + t/(k n : ℝ)^2) := by
  apply ae_all_iff.mpr
  intro n
  have hc : ((k n : ℝ)^2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (NNReal.coe_ne_zero.mpr (NeZero.ne _)))
  rw [ae_iff] at h ⊢
  have he := Real.volume_preimage_affine hc b {t | ¬ P t}
  rw [h, mul_zero] at he
  change volume {t | ¬ P (((k n : ℝ)^2)⁻¹*t+b)} = 0 at he
  simpa only [div_eq_inv_mul, add_comm] using he

private theorem window_stage_round_distance
    {F : MetricFlow.{u} (Iic (0 : ℝ))} (b : Iic (0 : ℝ)) (x : F.Slice b) (k : ℝ≥0) [NeZero k]
    (v : (F.rescaledPointedPair b x k).times) (ht : (b : ℝ) < 0)
    (θ : F.Slice (F.pointedPhysicalTime b x k v) ≃ RoundCylinder)
    (hθ : ∀ y z, edist y z = cylinderSliceEDist
      ⟨(F.pointedPhysicalTime b x k v : ℝ),
        (show (F.pointedPhysicalTime b x k v : ℝ) < b from
          F.pointedPhysicalTime_lt_pole b x k v).trans ht⟩
      (θ y) (θ z)) (y z : (F.rescaledPointedPair b x k).flow.Slice v) :
    dist y z = (k : ℝ) * roundCylinderLength
      ⟨(F.pointedPhysicalTime b x k v : ℝ),
        (show (F.pointedPhysicalTime b x k v : ℝ) < b from
          F.pointedPhysicalTime_lt_pole b x k v).trans ht⟩
      (θ (F.pointedPhysicalPoint b x k v y)) (θ (F.pointedPhysicalPoint b x k v z)) := by
  rw [dist_edist, F.edist_pointedPhysicalPoint, hθ, ENNReal.toReal_mul]
  rfl

/-- Round metric slices at almost every time immediately before the pole suffice
to embed almost every infinitesimal tangent slice isometrically into Euclidean
four-space. The geometry at the pole time can be unknown. -/
theorem ae_euclidean_embedding_of_past_round_window
    {F : MetricFlow.{u} (Iic (0 : ℝ))} {a : ℝ} (b : Iic (0 : ℝ)) (hab : a < b)
    (hb : (b : ℝ) < 0)
    (hround : ∀ᵐ t : ℝ, ∀ (ht : t ∈ Ioo a (b : ℝ)),
      ∃ θ : F.Slice ⟨t, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨t, ht.2.trans hb⟩ (θ y) (θ z))
    (x : F.Slice b)
    {Q : MetricFlowPair.{u} (Iic (0 : ℝ))} (hQ : F.IsTangentFlowAt b x Q) :
    ∀ᵐ t : ℝ, ∀ (htQ : t ∈ Q.times), t < 0 → ∃ e : Q.flow.Slice ⟨t, htQ⟩ → Euc 4,
      Isometry e ∧ IsClosed (range e) := by
  obtain ⟨k, hk, hscale, hc⟩ := hQ
  obtain ⟨C, _, hs, _, hconv⟩ := hc.exists_convergesWithinOnCompacts_of_Iic_subset
    (fun τ hτ => show τ ≤ 0 from (show τ ≤ (b : ℝ) from hτ).trans b.property)
  obtain ⟨κ, hκ, E, _, _, _, hnull, _, _, hwise⟩ :=
    hconv.exists_subsequence_timewise ordConnected_Iic
  have hgood : ∀ᵐ t ∂volume, t ∉ ⋂ n, E n := measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [hgood, ae_affine_window_zoom hround b k] with t hgood hθ
  intro htQ ht
  let C₁ := C.reindex (Option.map κ)
  have hJ : t ∈ (∅ : Set ℝ) ∪ {t} := Or.inr (mem_singleton _)
  have htw := hwise t ⟨ht.le, hgood⟩
  have hwin : Icc t t ⊆ Iic (0 : ℝ) := by
    simpa only [Icc_self, singleton_subset_iff, mem_Iic] using ht.le
  have hev : ∀ᶠ n in atTop, t ∈ C₁.times (some n) ∧ t ∈ C₁.times none :=
    ((htw t t hwin).2.1).mono fun _ hn => hn.2 ⟨hJ, le_rfl, le_rfl⟩
  have hpow : Tendsto (fun n => (k (κ n) : ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (hscale.comp hκ.tendsto_atTop)
  have htime : Tendsto (fun n => (b : ℝ) + t/(k (κ n) : ℝ)^2) atTop (𝓝 (b : ℝ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := (b : ℝ))).add
      ((tendsto_const_nhds (x := t)).div_atTop hpow)
  obtain ⟨N, hNmem⟩ := eventually_atTop.mp (hev.and (htime.eventually_const_lt hab))
  have hN (n : ℕ) (hn : N ≤ n) := (hNmem n hn).1
  let j (n : ℕ) := κ (n + N)
  let C₂ := C₁.reindex (Option.map (fun n => n+N))
  have hT (o : Option ℕ) : t ∈ C₂.times o := by
    cases o with
    | none => exact (hN N le_rfl).2
    | some n => exact (hN (n+N) (Nat.le_add_left _ _)).1
  let τ (n : ℕ) : (F.rescaledPointedPair b x (k (j n))).times :=
    ⟨t, C₂.subset_domain (some n) (hT (some n))⟩
  let w (n : ℕ) := F.pointedPhysicalTime b x (k (j n)) (τ n)
  have hw (n : ℕ) : (w n : ℝ) = (b : ℝ) + t/(k (j n):ℝ)^2 := by
    change (t - -((k (j n) : ℝ)^2*(b : ℝ))) / (k (j n) : ℝ)^2 = _
    field_simp [NNReal.coe_ne_zero.mpr (NeZero.ne (k (j n)))]
    ring
  have hwb (n : ℕ) : (w n : ℝ) < b := F.pointedPhysicalTime_lt_pole b x (k (j n)) (τ n)
  let s (n : ℕ) : Iio (0 : ℝ) := ⟨w n, (hwb n).trans hb⟩
  have hcoords (n : ℕ) : ∃ θ : F.Slice (w n) ≃ RoundCylinder,
      ∀ y z, edist y z = cylinderSliceEDist (s n) (θ y) (θ z) := by
    have hwin : (w n : ℝ) ∈ Ioo a (b : ℝ) :=
      ⟨(hw n).symm ▸ (hNmem (n+N) (Nat.le_add_left ..)).2,hwb n⟩
    have hphys : ∀ (ht : (w n : ℝ) ∈ Ioo a (b : ℝ)),
        ∃ θ : F.Slice ⟨w n, (ht.2.trans hb).le⟩ ≃ RoundCylinder,
        ∀ y z, edist y z = cylinderSliceEDist ⟨w n, ht.2.trans hb⟩ (θ y) (θ z) := by
      rw [hw]
      exact hθ (j n)
    exact hphys hwin
  choose θ hdist using hcoords
  have : TopologicalSpace.SeparableSpace (C₂.Space ⟨t, C₂.subset_ambient none (hT _)⟩) := hs _
  have htr := htw.comp_strictMono (strictMono_id.add_const N)
  have hkpos (n : ℕ) : 0 < (k (j n):ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (NeZero.ne _))
  have hkcon := hscale.comp (hκ.comp (strictMono_id.add_const N)).tendsto_atTop
  have hr : Tendsto (fun n => (k (j n):ℝ) * sliceRadius (s n)) atTop atTop := by
    apply tendsto_atTop_mono _ (hkcon.atTop_mul_const (sliceRadius_pos ⟨b, hb⟩))
    intro n
    apply mul_le_mul_of_nonneg_left _ (hkpos n).le
    apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonpos_left (hwb n).le (by norm_num)
  exact exists_isometry_of_retained_roundZoom (C := C₂) htr hT hJ s (fun n => k (j n))
    hkpos hr (fun n y => θ n (F.pointedPhysicalPoint b x (k (j n)) (τ n) y))
    (fun n y z => window_stage_round_distance b x (k (j n)) (τ n) hb (θ n) (hdist n) y z)

end BryantBlueprint.SphericalEnd
