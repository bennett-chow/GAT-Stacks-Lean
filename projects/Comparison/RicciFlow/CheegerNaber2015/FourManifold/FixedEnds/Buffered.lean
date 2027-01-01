/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedEnds.JetTransfer
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.Tolerance

/-! Exact annulus endpoints and the two supremum norms on an original fixed-window shell. -/
noncomputable section
open Set Manifold Metric Filter
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)

/-- The Cartesian C¹ error in (8.7), using the sum of the two separate supremum
norms over the actual lifted open annulus. -/
def annulusCartesianMetricError (G : V → V →L[ℝ] V →L[ℝ] ℝ) (a b : ℝ) : ℝ :=
  let A := (fun x : V => ‖x‖) ⁻¹' Ioo a b
  sSup ((fun x => ‖G x - cartesianFlatMetric‖) '' A) + sSup ((fun x => ‖fderiv ℝ G x‖) '' A)

/-- A single marked chart on a slightly larger compact band yields a diffeomorphism
from precisely the printed open annulus, with an independently prescribed image collar
width and Cartesian C¹ error. The construction keeps its original quotient. -/
theorem exists_exact_shell_of_marked_charts {a b ζ ε : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4)
    (hζ : 0 < ζ) (hε : 0 < ε) :
    ∃ t u γ : ℝ, 0 < t ∧ t < a ∧ b < u ∧ u < 4 ∧ 0 < γ ∧
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 4) ∞ M]
      (g : SmoothRiemannianMetric (𝓡 4) M) (p : M) (Q : RoundSphereQuotient.{0,0} V 3)
      (e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞),
      IsMarkedC1RoundShellApproximation Q g p t u γ e →
      ∃ E : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
        let d := fun y => (riemannianEDistOf g y p).toReal
        E.source = (fun z => z.1.val) ⁻¹' Ioo a b ∧ d ⁻¹' Ioo a b ⊆ E.target ∧
        E.target ⊆ d ⁻¹' Ioo (a-ζ) (b+ζ) ∧
        annulusCartesianMetricError
          (pullbackMetricCoefficients g (E ∘ roundShellCover Q)) a b < ε := by
  obtain ⟨C,hC,H⟩ := exists_shell_coordinate_metric_bound
  let η := min 1 (ε/(4*C))
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  have hη₁ : η ≤ 1 := min_le_left ..
  have hsmall : η*(4*C) ≤ ε := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right ..)
  let μ := min (min a (4-b)) (ζ/2)
  have hμ : 0 < μ := lt_min (lt_min ha (sub_pos.mpr hb)) (half_pos hζ)
  obtain ⟨w,l,c,hw,hwμ,hl,hlo,hhi,F,hF,hFx,hD⟩ :=
    exists_smooth_annulus_expansion ha hab hη hμ
  have hw₁ : w < a := hwμ.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hw₂ : w < 4-b := hwμ.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hwζ : w < ζ/2 := hwμ.trans_le (min_le_right ..)
  let γ := min η w / 2
  have hγ : 0 < γ := half_pos (lt_min hη hw)
  have hγ' : γ < min η w := half_lt_self (lt_min hη hw)
  have hγη := hγ'.le.trans (min_le_left ..)
  have hγw := hγ'.trans_le (min_le_right ..)
  refine ⟨a-w,b+w,γ,sub_pos.mpr hw₁,by linarith,by linarith,by linarith,hγ,?_⟩
  intro M _ _ _ g p Q e he
  obtain ⟨T,hS,hT,hlift⟩ := exists_affine_shell_lift Q ha (sub_pos.mpr hw₁) hl hlo hhi F hFx
  let E := T.trans e
  let d := fun y => (riemannianEDistOf g y p).toReal
  have hbuf (z : positiveRadius × Q.Q) (hz : z ∈ T.target) : z ∈ roundShell Q (a-w) (b+w) := by
    rw [hT] at hz
    exact ⟨hz.1.le,hz.2.le⟩
  have hsrc : E.source = (fun z => z.1.val) ⁻¹' Ioo a b := by
    rw [← hS]
    ext z
    exact ⟨And.left,fun hz => ⟨hz,he.source (hbuf _ (T.map_source hz))⟩⟩
  refine ⟨E,hsrc,?_,?_,?_⟩
  · intro y hy
    change a < d y ∧ d y < b at hy
    obtain ⟨ht,hnear⟩ := he.capture y (by change a-w ≤ d y; linarith [hy.1])
      (by change d y ≤ b+w; linarith [hy.2])
    refine ⟨ht,?_⟩
    change e.symm y ∈ T.target
    rw [hT]
    change (e.symm y).1.val ∈ Ioo (a-w) (b+w)
    change |(e.symm y).1.val-d y| < γ at hnear
    rw [abs_lt] at hnear
    constructor <;> linarith [hy.1,hy.2]
  · intro y hy
    have ht : y ∈ e.target := hy.1
    have hz := hbuf (e.symm y) hy.2
    have hnear := he.forward (e.symm y) hz
    have heq : e (e.symm y) = y := e.right_inv ht
    rw [heq] at hnear
    change |d y - (e.symm y).1.val| < γ at hnear
    rw [abs_lt] at hnear
    change a-w ≤ (e.symm y).1.val ∧ (e.symm y).1.val ≤ b+w at hz
    change d y ∈ Ioo (a-ζ) (b+ζ)
    constructor <;> linarith [hz.1,hz.2]
  · let A := pullbackMetricCoefficients g (E ∘ roundShellCover Q)
    let L := (fun z : V => ‖z‖) ⁻¹' Ioo a b
    have hjet (x : V) (hx : x ∈ L) :
        ‖A x - cartesianFlatMetric‖ ≤ C*η ∧ ‖fderiv ℝ A x‖ ≤ C*η := by
      obtain ⟨h₁,h₂⟩ := hlift x hx
      have hr : ‖F x‖ ∈ Ioo (a-w) (b+w) := by
        rw [h₂,← hlo,← hhi]
        exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left hx.1 hl) _,
          add_lt_add_left (mul_lt_mul_of_pos_left hx.2 hl) _⟩
      have hn : F x ≠ 0 := norm_ne_zero_iff.mp ((sub_pos.mpr hw₁).trans hr.1).ne'
      have hFs : roundShellCover Q (F x) ∈ e.source := by
        apply he.source
        change a-w ≤ (roundShellCover Q (F x)).1.val ∧ (roundShellCover Q (F x)).1.val ≤ b+w
        rw [roundShellCover_radius Q _ hn]
        exact ⟨hr.1.le,hr.2.le⟩
      have heq : T ∘ roundShellCover Q =ᶠ[𝓝 x] roundShellCover Q ∘ F :=
        Filter.eventually_of_mem ((isOpen_Ioo.preimage continuous_norm).mem_nhds hx)
          fun y hy => (hlift y hy).1
      obtain ⟨hval,hder⟩ := he.cartesian (F x) hr.1.le hr.2.le
      obtain ⟨hF₁,hF₂⟩ := hD x hx.1.le hx.2.le
      exact H M g Q T e F x η hη.le hη₁ hF hn hFs heq
        (hval.le.trans hγη) (hder.le.trans hγη) hF₁ hF₂
    have hn := mul_nonneg hC₀.le hη.le
    have hval : sSup ((fun x => ‖A x - cartesianFlatMetric‖) '' L) ≤ C*η :=
      Real.sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact (hjet x hx).1) hn
    have hder : sSup ((fun x => ‖fderiv ℝ A x‖) '' L) ≤ C*η :=
      Real.sSup_le (by rintro _ ⟨x,hx,rfl⟩; exact (hjet x hx).2) hn
    apply (add_le_add hval hder).trans_lt
    nlinarith [mul_pos hC₀ hη]

end DifferentialGeometry.FourManifold
