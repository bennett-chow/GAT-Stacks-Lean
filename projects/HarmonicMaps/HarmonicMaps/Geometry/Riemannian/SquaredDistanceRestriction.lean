/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Riemannian.RestrictionDistance
import HarmonicMaps.Geometry.Riemannian.HessianRestriction
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity

/-!
# Exact squared-distance geometry on an original open source

Centered distance equality transfers the same compact normal window, smooth
potential, eikonal identity and Hessian estimate. No source completeness or
connectedness is introduced by the transfer.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.Geometry.Riemannian
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [I.Boundaryless]

/-- Ambient squared-distance geometry transfers to the restricted source
on the same smaller compact ball, with the same Hessian coefficient. -/
theorem squaredDistance_potential_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (p : U) {r R K : ℝ} (hR : 0 < R) (hrR : r < R)
    (hball : riemannianBallOf g p.val R ⊆ U)
    (hc : IsCompact (riemannianClosedBallOf g p.val r))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p.val q).toReal ^ 2)
      (riemannianBallOf g p.val r))
    (heik : ∀ q ∈ riemannianBallOf g p.val r,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p.val z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ q ∈ riemannianBallOf g p.val r, ∀ v : TangentSpace I q,
      |hessFun g (fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p.val z).toReal ^ 2)
        q v v - g.inner q v v| ≤
        K ^ 2 * (riemannianEDistOf g p.val q).toReal ^ 2 * g.inner q v v) :
    IsCompact (riemannianClosedBallOf (g.restrictOpen U) p r) ∧
      let f := fun q : U =>
        (1 / 2 : ℝ) * (riemannianEDistOf (g.restrictOpen U) p q).toReal ^ 2
      ContMDiffOn I 𝓘(ℝ) ∞ f (riemannianBallOf (g.restrictOpen U) p r) ∧
      ∀ q ∈ riemannianBallOf (g.restrictOpen U) p r,
        (g.restrictOpen U).inner q (gradFun (g.restrictOpen U) f q)
          (gradFun (g.restrictOpen U) f q) = 2 * f q ∧
        ∀ v : TangentSpace I q,
          |hessFun (g.restrictOpen U) f q v v - (g.restrictOpen U).inner q v v| ≤
            K ^ 2 * (riemannianEDistOf (g.restrictOpen U) p q).toReal ^ 2 *
              (g.restrictOpen U).inner q v v := by
  let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p.val q).toReal ^ 2
  let fU := fun q : U =>
    (1 / 2 : ℝ) * (riemannianEDistOf (g.restrictOpen U) p q).toReal ^ 2
  have hsmall : riemannianBallOf g p.val r ⊆ U :=
    (riemannianBallOf_mono g p.val hrR.le).trans hball
  have hballs := Metric.riemannianBallOf_restrictOpen_eq_preimage_of_subset g U p hsmall
  have hclosed : riemannianClosedBallOf g p.val r ⊆ U := by
    intro q hq
    exact hball (hq.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hrR))
  have hcompact : IsCompact (riemannianClosedBallOf (g.restrictOpen U) p r) := by
    rw [Metric.riemannianClosedBallOf_restrictOpen_eq_preimage_of_ball_subset
      g U p hR hrR hball]
    exact Topology.IsInducing.subtypeVal.isCompact_preimage' hc (by simpa using hclosed)
  have hO : IsOpen (riemannianBallOf g p.val r) :=
    isOpen_lt (continuous_riemannianEDist g p.val) continuous_const
  have hOU : IsOpen (riemannianBallOf (g.restrictOpen U) p r) :=
    isOpen_lt (continuous_riemannianEDist (g.restrictOpen U) p) continuous_const
  have hmem (q : U) (hq : q ∈ riemannianBallOf (g.restrictOpen U) p r) :
      (q : M) ∈ riemannianBallOf g p.val r :=
    (riemannianEDistOf_le_restrictOpen g U p q).trans_lt hq
  have hd (q : U) (hq : q ∈ riemannianBallOf (g.restrictOpen U) p r) :
      riemannianEDistOf (g.restrictOpen U) p q = riemannianEDistOf g p.val q.val :=
    Metric.riemannianEDistOf_restrictOpen_eq_of_mem_ball g U p q hsmall (hmem q hq)
  have heq (q : U) (hq : q ∈ riemannianBallOf (g.restrictOpen U) p r) :
      fU q = f (q : M) := by dsimp only [fU, f]; rw [hd q hq]
  have hfs : ContMDiffOn I 𝓘(ℝ) ∞ (fun q : U => f (q : M))
      (riemannianBallOf (g.restrictOpen U) p r) := by
    rw [hballs]
    exact hf.comp (contMDiff_subtype_val (I := I) (U := U)).contMDiffOn (fun _ hx => hx)
  refine ⟨hcompact, hfs.congr (fun q hq => heq q hq), ?_⟩
  intro q hq
  have hnear : fU =ᶠ[𝓝 q] (fun z : U => f (z : M)) := by
    filter_upwards [hOU.mem_nhds hq] with z hz
    exact heq z hz
  have hgrad : gradFun (g.restrictOpen U) fU q = gradFun g f (q : M) := by
    calc
      _ = gradFun (g.restrictOpen U) (fun z : U => f (z : M)) q := by
        rw [gradFun, gradFun, hnear.mfderiv_eq, hnear.eq_of_nhds]
        rfl
      _ = _ := by
        simpa only [mfderiv_subtype_val_apply] using! gradFun_restrictOpen g U f q
          ((hf.contMDiffAt (hO.mem_nhds (hmem q hq))).mdifferentiableAt (by simp))
  constructor
  · change g.inner (q : M) (gradFun (g.restrictOpen U) fU q)
      (gradFun (g.restrictOpen U) fU q) = 2 * fU q
    rw [hgrad, heq q hq]
    exact heik q (hmem q hq)
  · intro v
    change |hessFun (g.restrictOpen U) fU q v v - g.inner (q : M) v v| ≤
      K ^ 2 * (riemannianEDistOf (g.restrictOpen U) p q).toReal ^ 2 * g.inner (q : M) v v
    rw [hessFun_congr (g.restrictOpen U) hnear,
      hessFun_restrictOpen_of_contMDiffOn g U hO hf q (hmem q hq),
      mfderiv_subtype_val_apply, hd q hq]
    exact herr q (hmem q hq) v

end DifferentialGeometry.Geometry.Riemannian
end
