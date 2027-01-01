/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Order
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Comparable
import RicciFlow.CheegerNaber2015.FourManifold.ALE.Relabel

/-! A single orthogonal quotient marks every sufficiently large rescaling of the original end. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Curvature Metric.SplitCone
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
local notation "AVR" => PDE.RicciFlow.Perelman.KappaSolutions.asymptoticVolumeRatio
variable {M : Type} [TopologicalSpace M] [ChartedSpace V₄ M] [IsManifold (𝓡 4) ∞ M]
  [T2Space M] [T2Space (TangentBundle (𝓡 4) M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- A fixed spherical space form works at infinity, simultaneously for every requested
band and every tolerance. The exact asymptotic volume is the reciprocal of its deck order.
Each sufficiently large original metric annulus has a smooth chart on this very quotient. -/
theorem exists_stable_round_model_at_infinity (g : SmoothRiemannianMetric (𝓡 4) M)
    (hg : RiemannianMetricComplete g) (p : M) (hflat : ∀ x, metricRicciAt g x = 0)
    (hV : 0 < AVR g p) : ∃ Q : RoundSphereQuotient.{0, 0} V₄ 3,
      (AVR g p).toReal = (Nat.card Q.Γ : ℝ)⁻¹ ∧
      ∀ {a b ε : ℝ}, 0 < a → a ≤ b → b < 4 → 0 < ε → ∀ᶠ s : ℝ in atTop, ∀ hs : 0 < s,
      let G := scaleMetric (s⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr hs)) g
      HasRoundQuotientApproximation G (hg.scaleMetric _ _) p Q 2 ε ∧
        ∃ e : PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) M ∞,
          IsMarkedC1RoundShellApproximation Q G p a b ε e := by
  classical
  obtain ⟨k,models,_,hν,H⟩ := exists_exact_asymptotic_group_order g hg p hflat hV
  obtain ⟨η,hη,hcompare⟩ := exists_comparable_original_ball_threshold models
  obtain ⟨c,hc⟩ := eventually_atTop.mp <| (eventually_gt_atTop (0:ℝ)).and
    (H (a := 1) (b := 2) (ε := η) zero_lt_one (by norm_num) (by norm_num) hη)
  have hcpos : 0 < c := (hc c le_rfl).1
  let I := Ioi c
  have hp (s : I) : 0 < s.val := hcpos.trans s.property
  choose F hF hcard hmark _ using fun s : I => (hc s.val s.property.le).2 (hp s)
  let anchor : I := ⟨c+1,show c < c+1 by linarith⟩
  let E := {s : I | HasMarkedQuotientIsometry (F anchor) (F s)}
  have hloc (s : I) : ∀ᶠ t in 𝓝 s, HasMarkedQuotientIsometry (F s) (F t) := by
    have hs : s.val ∈ Ioo (s.val/2) (2*s.val) := ⟨half_lt_self (hp s),by linarith [hp s]⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hs)]
      with t ht
    exact hcompare M g hg p s.val t.val (hp s) (hp t) _ _ (hF s) (hF t) ht.2.le
      (by linarith [ht.1]) (hmark s) (hmark t)
  have ho : IsOpen E := isOpen_iff_mem_nhds.mpr (fun s hs =>
    (hloc s).mono (fun t ht => (show HasMarkedQuotientIsometry (F anchor) (F s) from hs).trans ht))
  have hco : IsOpen Eᶜ := isOpen_iff_mem_nhds.mpr (fun s hs =>
    (hloc s).mono (fun t ht hct => hs ((show HasMarkedQuotientIsometry (F anchor) (F t)
      from hct).trans ht.symm)))
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  have hall : E = univ := (show IsClopen E from ⟨isOpen_compl_iff.mp hco,ho⟩).eq_univ
    ⟨anchor,HasMarkedQuotientIsometry.refl _⟩
  refine ⟨F anchor,by rwa [hcard],?_⟩
  intro a b ε ha hab hb hε
  let d := min ε η
  have hd : 0 < d := lt_min hε hη
  filter_upwards [H ha hab hb hd,eventually_gt_atTop c] with s hobs hs
  intro hpos
  let z : I := ⟨s,hs⟩
  obtain ⟨D,hD,_,hb',P,hP⟩ := hobs hpos
  have hz : HasMarkedQuotientIsometry (F anchor) (F z) := (hall ▸ mem_univ z : z ∈ E)
  have hD' := hcompare M g hg p s s (hp z) hpos (F z) D (hF z) hD (by linarith)
    (by linarith) (hmark z) (hb'.mono (min_le_right ..))
  have hiso := hz.trans hD'
  obtain ⟨O,hO,_⟩ := hiso.exists_conjugacy
  obtain ⟨e,_,he⟩ := hP.of_conjugate ha O hO
  exact ⟨(hb'.of_marked_isometry hiso.symm).mono (min_le_left ..),e,he.mono (min_le_left ..)⟩

end DifferentialGeometry.FourManifold
