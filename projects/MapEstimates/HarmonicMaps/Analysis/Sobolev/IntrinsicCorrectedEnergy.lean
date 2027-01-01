/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Analysis.Sobolev.IntrinsicRegularizedEnergy
import HarmonicMaps.Analysis.Calculus.AbsolutelyContinuousMonotone

/-! # Corrected intrinsic radial energy

Actual weak stationarity and the squared-distance Hessian bound give the
curvature error in the derivative. An exponential integrating factor has a
nonnegative derivative, without assuming differentiability at every radius.

Source: Chow--Jiang--Naber, Chapter4, `l:regularized_energy:curved_drops`
and `e:regularized_energy:curved_uniform_budget`, V155. These APIs use global
intrinsic H1 witnesses; identification for maps defined only on the original
source ball is a separate obligation.
-/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter Function DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Integral.Measure
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable {g : SmoothRiemannianMetric I M} {n : ℕ} {u : M → Fin n → ℝ}

/-- The signed derivative residual is bounded by the actual quadratic Hessian
error times the regularized energy. -/
theorem IsIntrinsicDomainStationary.ae_abs_deriv_regularizedIntrinsicDirichletEnergy_sub_le
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {R K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R))
    (heik : ∀ q ∈ riemannianBallOf g p R,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p R, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → r < R →
      let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
      |deriv (regularizedIntrinsicDirichletEnergy hu p) r -
        4 * r ^ (-(Module.finrank ℝ E : ℝ) - 1) *
          (∫ x in riemannianBallOf g p r,
            ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2 ∂riemannianVolumeMeasure I M g)| ≤
        ((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * r *
          regularizedIntrinsicDirichletEnergy hu p r := by
  filter_upwards [ae_hasDerivAt_regularizedIntrinsicDirichletEnergy hu p R] with r hdr hr hrR
  have hD := hdr hr hrR
  have hV := h.abs_regularized_virial_le p hRc hf heik hr hrR (ε := K ^ 2 * r ^ 2)
  have hsmall : ∀ x ∈ riemannianClosedBallOf g p r, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ (K ^ 2 * r ^ 2) * g.inner x v v := by
    intro x hx v
    have hxR : x ∈ riemannianBallOf g p R :=
      hx.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hr.trans hrR)).mpr hrR)
    apply (herr x hxR v).trans
    have hdist : (riemannianEDistOf g p x).toReal ≤ r := by
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
      rwa [ENNReal.toReal_ofReal hr.le] at hle
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ ENNReal.toReal_nonneg hr.le).mpr hdist) (sq_nonneg K))
      (metric_inner_self_nonneg g x v)
  specialize hV hsmall
  dsimp only at hV hD ⊢
  have hp1 : r ^ (1 - (Module.finrank ℝ E : ℝ)) =
      r ^ (2 - (Module.finrank ℝ E : ℝ)) / r := by
    rw [show 1 - (Module.finrank ℝ E : ℝ) = 2 - (Module.finrank ℝ E : ℝ) - 1 by ring,
      Real.rpow_sub hr, Real.rpow_one]
  have hp3 : r ^ (-(Module.finrank ℝ E : ℝ) - 1) =
      r ^ (2 - (Module.finrank ℝ E : ℝ)) / r ^ 3 := by
    rw [show -(Module.finrank ℝ E : ℝ) - 1 = 2 - (Module.finrank ℝ E : ℝ) - 3 by ring,
      Real.rpow_sub hr]
    norm_num
  have halg (P A B J m : ℝ) :
      (2 - m) * (P / r) * A + P * (4 / r ^ 3) * B - 4 * (P / r ^ 3) * J =
        -(P / r) * ((m - 2) * A - (4 / r ^ 2) * B + (4 / r ^ 2) * J) := by
    field_simp [hr.ne']
    ring
  have hP : 0 ≤ r ^ (2 - (Module.finrank ℝ E : ℝ)) / r := by positivity
  rw [hD.deriv, hp1, hp3, halg, abs_mul, abs_neg, abs_of_nonneg hP]
  apply (mul_le_mul_of_nonneg_left hV hP).trans_eq
  unfold regularizedIntrinsicDirichletEnergy
  field_simp [hr.ne']

omit [I.Boundaryless] in
/-- The curvature integrating factor uses the dimension and the same sectional
curvature parameter as the Hessian bound. -/
def correctedIntrinsicDirichletEnergy
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (K r : ℝ) : ℝ :=
  Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * r ^ 2 / 2) *
    regularizedIntrinsicDirichletEnergy hu p r

omit [I.Boundaryless] in
/-- The exponential correction preserves nonnegativity. -/
theorem correctedIntrinsicDirichletEnergy_nonneg
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (K : ℝ)
    {r : ℝ} (hr : 0 ≤ r) : 0 ≤ correctedIntrinsicDirichletEnergy hu p K r :=
  mul_nonneg (Real.exp_pos _).le (regularizedIntrinsicDirichletEnergy_nonneg hu p hr)

omit [I.Boundaryless] in
/-- The corrected energy is absolutely continuous on positive compact intervals. -/
theorem absolutelyContinuousOnInterval_correctedIntrinsicDirichletEnergy
    (hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)) (p : M) (K : ℝ)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    AbsolutelyContinuousOnInterval (correctedIntrinsicDirichletEnergy hu p K) a b := by
  have hexp : ContDiff ℝ 1
      (fun r : ℝ => Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * r ^ 2 / 2)) := by
    fun_prop
  exact hexp.contDiffOn.absolutelyContinuousOnInterval.mul
    (absolutelyContinuousOnInterval_regularizedIntrinsicDirichletEnergy hu p ha hb)


/-- The corrected derivative is trapped between its nonnegative radial term
and that term plus twice the explicit curvature error. -/
theorem IsIntrinsicDomainStationary.ae_deriv_correctedIntrinsicDirichletEnergy_bounds
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {R K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R))
    (heik : ∀ q ∈ riemannianBallOf g p R,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p R, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → r < R →
      let f := fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2
      let L := 4 * Real.exp (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2 * r ^ 2 / 2) *
        r ^ (-(Module.finrank ℝ E : ℝ) - 1) *
          (∫ x in riemannianBallOf g p r,
            ∑ a, (mvfderiv I f x ((hu a).weakGrad x)) ^ 2 ∂riemannianVolumeMeasure I M g)
      L ≤ deriv (correctedIntrinsicDirichletEnergy hu p K) r ∧
        deriv (correctedIntrinsicDirichletEnergy hu p K) r ≤
          L + 2 * (((Module.finrank ℝ E : ℝ) + 2) * K ^ 2) * r *
            correctedIntrinsicDirichletEnergy hu p K r := by
  filter_upwards [h.ae_abs_deriv_regularizedIntrinsicDirichletEnergy_sub_le
    p hRc hf heik herr, ae_hasDerivAt_regularizedIntrinsicDirichletEnergy hu p R]
    with r hb hd hr hrR
  have hbounds := abs_le.mp (hb hr hrR)
  let a := ((Module.finrank ℝ E : ℝ) + 2) * K ^ 2
  have hexp : HasDerivAt (fun t : ℝ => Real.exp (a * t ^ 2 / 2))
      (Real.exp (a * r ^ 2 / 2) * (a * r)) r := by
    convert (Real.hasDerivAt_exp (a * r ^ 2 / 2)).comp r
      (((hasDerivAt_id r).pow 2).const_mul a |>.div_const 2) using 1
    · ext t
      simp
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have htotal := hexp.mul (hd hr hrR).differentiableAt.hasDerivAt
  change HasDerivAt (correctedIntrinsicDirichletEnergy hu p K)
    (Real.exp (a * r ^ 2 / 2) * (a * r) * regularizedIntrinsicDirichletEnergy hu p r +
      Real.exp (a * r ^ 2 / 2) * deriv (regularizedIntrinsicDirichletEnergy hu p) r) r at htotal
  have hlo := mul_le_mul_of_nonneg_left hbounds.1 (Real.exp_pos (a * r ^ 2 / 2)).le
  have hhi := mul_le_mul_of_nonneg_left hbounds.2 (Real.exp_pos (a * r ^ 2 / 2)).le
  dsimp only [a] at htotal hlo hhi
  dsimp only [correctedIntrinsicDirichletEnergy]
  rw [htotal.deriv]
  constructor <;> nlinarith only [hlo, hhi]


/-- The corrected intrinsic energy is monotone throughout its positive normal
window. This conclusion uses a.e. derivatives and absolute continuity. -/
theorem IsIntrinsicDomainStationary.monotoneOn_correctedIntrinsicDirichletEnergy
    {hu : ∀ a, MemW1pIntrinsicWitness g 2 (fun x => u x a)}
    (h : IsIntrinsicDomainStationary hu) (p : M) {R K : ℝ}
    (hRc : IsCompact (riemannianClosedBallOf g p R))
    (hf : ContMDiffOn I 𝓘(ℝ) ∞
      (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2)
      (riemannianBallOf g p R))
    (heik : ∀ q ∈ riemannianBallOf g p R,
      let f := fun z => (1 / 2 : ℝ) * (riemannianEDistOf g p z).toReal ^ 2
      g.inner q (gradFun g f q) (gradFun g f q) = 2 * f q)
    (herr : ∀ x ∈ riemannianBallOf g p R, ∀ v : TangentSpace I x,
      |hessFun g (fun q => (1 / 2 : ℝ) * (riemannianEDistOf g p q).toReal ^ 2) x v v -
        g.inner x v v| ≤ K ^ 2 * (riemannianEDistOf g p x).toReal ^ 2 * g.inner x v v) :
    MonotoneOn (correctedIntrinsicDirichletEnergy hu p K) (Ioo 0 R) := by
  have hb := h.ae_deriv_correctedIntrinsicDirichletEnergy_bounds p hRc hf heik herr
  intro s hs r hr hsr
  have hAC := absolutelyContinuousOnInterval_correctedIntrinsicDirichletEnergy hu p K hs.1 hr.1
  have hD : ∀ᵐ t ∂volume.restrict (uIcc s r),
      0 ≤ deriv (correctedIntrinsicDirichletEnergy hu p K) t := by
    filter_upwards [ae_restrict_of_ae hb, ae_restrict_mem measurableSet_uIcc] with t ht htI
    rw [uIcc_of_le hsr] at htI
    have htpos := hs.1.trans_le htI.1
    have htR := htI.2.trans_lt hr.2
    apply le_trans _ (ht htpos htR).1
    apply mul_nonneg
    · positivity
    · exact integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  exact (hAC.monotoneOn_of_deriv_nonneg_ae hD) left_mem_uIcc right_mem_uIcc hsr

end DifferentialGeometry.Analysis.Sobolev.IntrinsicLp
end
