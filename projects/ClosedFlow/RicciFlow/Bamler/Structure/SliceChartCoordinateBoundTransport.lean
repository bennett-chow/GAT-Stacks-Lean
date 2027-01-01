/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Transport.TerminalWorldline
import RicciFlow.Analysis.Heat.Evolving.TwoPoleWasserstein
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Bamler.Regularity.CurvatureRadius
import RicciFlow.Geometry.Metric.WassersteinMoments

/-! # Ordinary cylinders are transported close to their center

Under the two-sided curvature-radius bound `|Rm| ≤ (s/2)⁻²` on the time-`t`
ball of radius `s/2` around `q`, every point `(x, t')` with `d_t(q, x) < 3s/10`
and `|t' - t| ≤ s²/16` has conjugate kernel within `C s` of the kernel of
`(q, t)` in `W1` at the earlier time `t - s²/8`. This is the inclusion of the
ordinary parabolic neighborhood in a `P*` neighborhood (Bamler,
arXiv:2008.07093v3, heat-kernel paper, the corollary placing `P` inside `P*`),
in the form used by Bamler III `Lem_splitting_map_HE_control_beyond`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Topology ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

/-- The dimensionless transport constant of the ordinary cylinder. -/
def sliceTransportConstant : ℝ :=
  3 / 10 + localKernelLocationConstant 4 (4 * Real.exp (-8) / 5) 4 / 4

theorem sliceTransportConstant_pos : 0 < sliceTransportConstant := by
  have h := localKernelLocationConstant_pos 4 (K := 4)
    (by positivity : (0 : ℝ) < 4 * Real.exp (-8) / 5)
  unfold sliceTransportConstant
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] [CompactSpace M] [ConnectedSpace M] in
/-- The curvature radius bounds the Ricci tensor on its own ball and window. -/
theorem sqrt_normSq0S_ricciAt_le_of_isCurvatureRadius
    (hdim : Module.finrank ℝ E = 4) {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) {q : M} {t s : ℝ}
    (hrad : IsCurvatureRadius S q t (s / 2))
    {r : ℝ} (hr : r ∈ D.carrier) (hrt : |r - t| ≤ (s / 2) ^ 2) {y : M}
    (hy : riemannianEDistOf (S.base.metric t) q y < ENNReal.ofReal (s / 2)) :
    Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤ 64 / s ^ 2 := by
  have h := hrad.2 r hr hrt y hy
  have h2 := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
    S.base.metric D r y
  have h3 : Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 *
        Real.sqrt (normSq0S (S.base.metric r) y 4 (S.base.rm04 r y)) := h2
  rw [hdim] at h3
  have he : (s / 2)⁻¹ ^ 2 = 4 / s ^ 2 := by
    rw [inv_pow, div_pow]
    field_simp
    norm_num
  rw [he] at h
  calc
    _ ≤ ((4 : ℕ) : ℝ) ^ 2 * Real.sqrt (normSq0S (S.base.metric r) y 4 (S.base.rm04 r y)) := h3
    _ ≤ ((4 : ℕ) : ℝ) ^ 2 * (4 / s ^ 2) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = 64 / s ^ 2 := by push_cast; ring

/-- A terminal pole of the ordinary cylinder stays close to its own Dirac
measure over a backward time `s²/16`. -/
theorem kernel_terminal_wasserstein_le_of_isCurvatureRadius
    (hdim : Module.finrank ℝ E = 4) {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {q x : M} {t s T₁ T₂ : ℝ} (hs : 0 < s) (hrad : IsCurvatureRadius S q t (s / 2))
    (hx : riemannianEDistOf (S.base.metric t) q x < ENNReal.ofReal (3 / 10 * s))
    (ha : a ≤ t - s ^ 2 / 8) (hb : t + s ^ 2 / 16 ≤ b)
    (hT₂ : T₂ ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16)) (hT₁ : T₁ ∈ Icc (T₂ - s ^ 2 / 16) T₂) :
    (riemannianWassersteinOne (S.base.metric T₁)
      (conjugateKernelProbability S.base.metric K hK
        (show a ≤ T₁ by linarith only [ha, hT₁.1, hT₂.1, sq_nonneg s]) hT₁.2
        (show T₂ ≤ b by linarith only [hb, hT₂.2]) x)
      (Measure.dirac x).toProbabilityMeasure).toReal ≤
      localKernelLocationConstant 4 (4 * Real.exp (-8) / 5) 4 * (s / 4) := by
  have _ : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hs2 : 0 < s ^ 2 := by positivity
  have hsup : Real.timeDisplacementSup (t - s ^ 2 / 8) (t + s ^ 2 / 16) t = s ^ 2 / 8 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith only [hs2])]
    rw [show t - s ^ 2 / 8 - t = -(s ^ 2 / 8) by ring, show t + s ^ 2 / 16 - t = s ^ 2 / 16 by ring,
      abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by linarith only [hs2])
  have hRicBall : ∀ r ∈ Icc (t - s ^ 2 / 8) (t + s ^ 2 / 16), ∀ y,
      riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (s / 5) →
        Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤ 64 / s ^ 2 := by
    intro r hr y hy
    apply sqrt_normSq0S_ricciAt_le_of_isCurvatureRadius hdim S hrad
      (hcarrier ⟨ha.trans hr.1, hr.2.trans hb⟩)
    · rw [abs_le]
      constructor <;> linarith only [hr.1, hr.2, hs2]
    · calc
        _ ≤ riemannianEDistOf (S.base.metric t) q x + riemannianEDistOf (S.base.metric t) x y :=
          riemannianEDistOf_triangle _ _ _ _
        _ < ENNReal.ofReal (3 / 10 * s) + ENNReal.ofReal (s / 5) := ENNReal.add_lt_add hx hy
        _ = ENNReal.ofReal (s / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring
  have hslab : Icc (t - s ^ 2 / 8) (t + s ^ 2 / 16) ⊆ D.carrier :=
    fun r hr => hcarrier ⟨ha.trans hr.1, hr.2.trans hb⟩
  have hreg' : Ioo (t - s ^ 2 / 8) (t + s ^ 2 / 16) ⊆ D.regular :=
    fun r hr => hreg ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
  have hsub := ball_subset_of_local_ricci_norm S hS (a := t - s ^ 2 / 8) (b := t + s ^ 2 / 16)
    (K := 64 / s ^ 2) (t := T₂) (t₀ := t) (R := s / 5) (by positivity) x hslab hreg' hRicBall
    ⟨by linarith only [hT₂.1, hs2], hT₂.2⟩ ⟨by linarith only [hs2], by linarith only [hs2]⟩
  have h8 : 64 / s ^ 2 * (s ^ 2 / 8) = 8 := by field_simp; norm_num
  rw [hsup, h8] at hsub
  have hRic : ∀ r ∈ Icc (T₂ - s ^ 2 / 16) T₂, ∀ y : M,
      riemannianEDistOf (S.base.metric T₂) x y < ENNReal.ofReal (Real.exp (-8) * (s / 5)) →
        Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤ 64 / s ^ 2 := by
    intro r hr y hy
    exact hRicBall r ⟨by linarith only [hr.1, hT₂.1], by linarith only [hr.2, hT₂.2]⟩ y
      (hsub hy)
  have hw := kernel_terminal_worldline_moment_le S hS (a₀ := a) (b₀ := b)
    (θ := T₂ - s ^ 2 / 16) (b := T₂) (R := Real.exp (-8) * (s / 5)) (Λ := 64 / s ^ 2)
    (by linarith only [hs2]) (by positivity) (by positivity) hcarrier hreg hg
    (by linarith only [ha, hT₂.1, hs2]) (by linarith only [hb, hT₂.2]) x hRic K hK T₁ hT₁
  have e1 : Real.sqrt (T₂ - (T₂ - s ^ 2 / 16)) = s / 4 := by
    rw [show T₂ - (T₂ - s ^ 2 / 16) = (s / 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e2 : Real.exp (-8) * (s / 5) / (s / 4) = 4 * Real.exp (-8) / 5 := by
    field_simp
  have e3 : 64 / s ^ 2 * (T₂ - (T₂ - s ^ 2 / 16)) = 4 := by
    field_simp
    ring
  rw [e1, e2, e3, hdim] at hw
  have hsq : Real.sqrt (T₂ - T₁) ≤ s / 4 := by
    rw [← e1]
    exact Real.sqrt_le_sqrt (by linarith only [hT₁.1])
  exact hw.trans (mul_le_mul_of_nonneg_left hsq
    (localKernelLocationConstant_pos _ (by positivity)).le)

/-- Every point of the ordinary cylinder has conjugate kernel `W1`-close to the
kernel of the center at the earlier time `t - s²/8`. -/
theorem kernel_cylinder_wasserstein_le_of_isCurvatureRadius
    (hdim : Module.finrank ℝ E = 4) {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    {q x : M} {t s t' : ℝ} (hs : 0 < s) (hrad : IsCurvatureRadius S q t (s / 2))
    (hx : riemannianEDistOf (S.base.metric t) q x < ENNReal.ofReal (3 / 10 * s))
    (ha : a ≤ t - s ^ 2 / 8) (hb : t + s ^ 2 / 16 ≤ b)
    (ht' : t' ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16)) :
    (riemannianWassersteinOne (S.base.metric (t - s ^ 2 / 8))
      (conjugateKernelProbability S.base.metric K hK ha (sub_le_self t (by positivity))
        (show t ≤ b by linarith only [hb, sq_nonneg s]) q)
      (conjugateKernelProbability S.base.metric K hK ha
        (show t - s ^ 2 / 8 ≤ t' by linarith only [ht'.1, sq_nonneg s])
        (show t' ≤ b by linarith only [hb, ht'.2]) x)).toReal ≤
      sliceTransportConstant * s := by
  have hs2 : 0 < s ^ 2 := by positivity
  have hSR : ∀ r ∈ Ioo a b, ∀ (z : M) (v : TangentSpace I z),
      -2 * ricciTensor (S.base.metric r) z v v ≤
        deriv (fun u => (S.base.metric u).inner z v v) r := by
    intro r hr z v
    have hh := (metricDerivAt S hS ⟨r, hreg hr⟩ z v v).deriv
    simpa only [SolutionOn.family, SolutionOn.ricciAt, SolutionFamily.ricciAt,
      metricRicciAt_apply_eq_ricciTensor] using hh.symm.le
  have htb : t ≤ b := by linarith only [hb, hs2]
  have ht'b : t' ≤ b := by linarith only [hb, ht'.2]
  have hut : t - s ^ 2 / 8 ≤ t := by linarith only [hs2]
  have hut' : t - s ^ 2 / 8 ≤ t' := by linarith only [ht'.1, hs2]
  have hSRle {τ : ℝ} (hτ : τ ≤ b) : ∀ r ∈ Ioo (t - s ^ 2 / 8) τ, ∀ (z : M)
      (v : TangentSpace I z), -2 * ricciTensor (S.base.metric r) z v v ≤
        deriv (fun u => (S.base.metric u).inner z v v) r :=
    fun r hr => hSR r ⟨ha.trans_lt hr.1, hr.2.trans_le hτ⟩
  have hP1 := hK.wassersteinOne_two_poles_toReal_mono hg ha hut le_rfl htb le_rfl htb
    (hSRle htb) q x
  rw [conjugateKernelProbability_self, conjugateKernelProbability_self,
    riemannianWassersteinOne_dirac_dirac] at hP1
  have hP1' := hP1.trans (ENNReal.toReal_le_of_le_ofReal (by positivity) hx.le)
  have hP2 : (riemannianWassersteinOne (S.base.metric (t - s ^ 2 / 8))
      (conjugateKernelProbability S.base.metric K hK ha hut htb x)
      (conjugateKernelProbability S.base.metric K hK ha hut' ht'b x)).toReal ≤
        localKernelLocationConstant 4 (4 * Real.exp (-8) / 5) 4 * (s / 4) := by
    rcases le_total t' t with h | h
    · have hm := hK.wassersteinOne_two_poles_toReal_mono hg ha hut' h htb le_rfl ht'b
        (hSRle ht'b) x x
      rw [conjugateKernelProbability_self] at hm
      exact hm.trans (kernel_terminal_wasserstein_le_of_isCurvatureRadius hdim S hS hK hg
        hcarrier hreg hs hrad hx ha hb (T₂ := t) (T₁ := t')
        ⟨by linarith only [hs2], by linarith only [hs2]⟩ ⟨ht'.1, h⟩)
    · have hm := hK.wassersteinOne_two_poles_toReal_mono hg ha hut le_rfl htb h ht'b
        (hSRle htb) x x
      rw [conjugateKernelProbability_self] at hm
      have hT := kernel_terminal_wasserstein_le_of_isCurvatureRadius hdim S hS hK hg
        hcarrier hreg hs hrad hx ha hb (T₂ := t') (T₁ := t) ht'
        ⟨by linarith only [ht'.2], h⟩
      rw [riemannianWassersteinOne_comm (S.base.metric t)
        (conjugateKernelProbability S.base.metric K hK (ha.trans hut) h ht'b x)
        (Measure.dirac x).toProbabilityMeasure] at hT
      exact hm.trans hT
  have htri := riemannianWassersteinOne_toReal_triangle (S.base.metric (t - s ^ 2 / 8))
    (conjugateKernelProbability S.base.metric K hK ha hut htb q)
    (conjugateKernelProbability S.base.metric K hK ha hut htb x)
    (conjugateKernelProbability S.base.metric K hK ha hut' ht'b x)
  have he : 3 / 10 * s + localKernelLocationConstant 4 (4 * Real.exp (-8) / 5) 4 * (s / 4) =
      sliceTransportConstant * s := by
    unfold sliceTransportConstant
    ring
  calc
    _ ≤ _ := htri
    _ ≤ _ := add_le_add hP1' hP2
    _ = _ := he

end RicciFlow.Bamler.Structure
