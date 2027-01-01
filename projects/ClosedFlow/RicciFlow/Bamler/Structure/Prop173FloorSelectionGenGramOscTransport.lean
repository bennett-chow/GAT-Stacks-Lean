/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SliceChartCoordinateBoundTransport

/-! # Kernel transport on the large cylinder, general dimension

Bamler III, arXiv:2009.03243v2, `Lem_splitting_map_HE_control_beyond`. The general-dimension
ports of `kernel_terminal_wasserstein_le_of_isCurvatureRadius` and
`kernel_cylinder_wasserstein_le_of_isCurvatureRadius`, on the large ball `B_t(q, 19s/20)`.
The Ricci bound is a hypothesis: `|Ric| ≤ 2n²/s²` on `B_t(x, s/40)` over the window
`[t - s²/8, t + s²/16]`. Then `K · sup = n²/4`, the shrunken ball has radius
`e^{-n²/4} s/40`, and the worldline moment bound has `α = e^{-n²/4}/10`, `Λ(b - θ) = n²/8`.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport
open scoped Topology ContDiff ENNReal
namespace RicciFlow.Bamler.Structure

/-- The local kernel-location coefficient of the large cylinder in dimension `n`. -/
def gramOscLocationConstGen (n : ℕ) : ℝ :=
  localKernelLocationConstant n (Real.exp (-((n : ℝ) ^ 2 / 4)) / 10) ((n : ℝ) ^ 2 / 8)

theorem gramOscLocationConstGen_pos (n : ℕ) : 0 < gramOscLocationConstGen n :=
  localKernelLocationConstant_pos n (by positivity)

/-- The transport constant of the large cylinder in dimension `n`. -/
def gramOscTransportConstGen (n : ℕ) : ℝ := 19 / 20 + gramOscLocationConstGen n / 4

theorem gramOscTransportConstGen_pos (n : ℕ) : 0 < gramOscTransportConstGen n := by
  have := gramOscLocationConstGen_pos n
  unfold gramOscTransportConstGen
  positivity

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A terminal pole stays close to its own Dirac measure over a backward time `s²/16`,
given `|Ric| ≤ 2n²/s²` on `B_t(x, s/40)` over `[t - s²/8, t + s²/16]`. -/
theorem gramOsc_terminal_wasserstein_le_gen {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hn : 0 < Module.finrank ℝ E) {x : M} {t s T₁ T₂ : ℝ} (hs : 0 < s)
    (hRicBall : ∀ r ∈ Icc (t - s ^ 2 / 8) (t + s ^ 2 / 16), ∀ y,
      riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (s / 40) →
        Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤
          2 * (Module.finrank ℝ E : ℝ) ^ 2 / s ^ 2)
    (ha : a ≤ t - s ^ 2 / 8) (hb : t + s ^ 2 / 16 ≤ b)
    (hT₂ : T₂ ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16)) (hT₁ : T₁ ∈ Icc (T₂ - s ^ 2 / 16) T₂) :
    (riemannianWassersteinOne (S.base.metric T₁)
      (conjugateKernelProbability S.base.metric K hK
        (show a ≤ T₁ by linarith only [ha, hT₁.1, hT₂.1, sq_nonneg s]) hT₁.2
        (show T₂ ≤ b by linarith only [hb, hT₂.2]) x)
      (Measure.dirac x).toProbabilityMeasure).toReal ≤
      gramOscLocationConstGen (Module.finrank ℝ E) * (s / 4) := by
  have _ : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  set n : ℝ := (Module.finrank ℝ E : ℝ) with hndef
  have hs2 : 0 < s ^ 2 := by positivity
  have hK0 : 0 ≤ 2 * n ^ 2 / s ^ 2 := by positivity
  have hsup : Real.timeDisplacementSup (t - s ^ 2 / 8) (t + s ^ 2 / 16) t = s ^ 2 / 8 := by
    rw [Real.timeDisplacementSup_eq_max (by linarith only [hs2])]
    rw [show t - s ^ 2 / 8 - t = -(s ^ 2 / 8) by ring, show t + s ^ 2 / 16 - t = s ^ 2 / 16 by ring,
      abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact max_eq_left (by linarith only [hs2])
  have hslab : Icc (t - s ^ 2 / 8) (t + s ^ 2 / 16) ⊆ D.carrier :=
    fun r hr => hcarrier ⟨ha.trans hr.1, hr.2.trans hb⟩
  have hreg' : Ioo (t - s ^ 2 / 8) (t + s ^ 2 / 16) ⊆ D.regular :=
    fun r hr => hreg ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩
  have hsub := ball_subset_of_local_ricci_norm S hS (a := t - s ^ 2 / 8) (b := t + s ^ 2 / 16)
    (K := 2 * n ^ 2 / s ^ 2) (t := T₂) (t₀ := t) (R := s / 40) hK0 x hslab hreg' hRicBall
    ⟨by linarith only [hT₂.1, hs2], hT₂.2⟩ ⟨by linarith only [hs2], by linarith only [hs2]⟩
  have h8 : 2 * n ^ 2 / s ^ 2 * (s ^ 2 / 8) = n ^ 2 / 4 := by field_simp; ring
  rw [hsup, h8] at hsub
  have hRic : ∀ r ∈ Icc (T₂ - s ^ 2 / 16) T₂, ∀ y : M,
      riemannianEDistOf (S.base.metric T₂) x y <
        ENNReal.ofReal (Real.exp (-(n ^ 2 / 4)) * (s / 40)) →
        Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤ 2 * n ^ 2 / s ^ 2 := by
    intro r hr y hy
    exact hRicBall r ⟨by linarith only [hr.1, hT₂.1], by linarith only [hr.2, hT₂.2]⟩ y
      (hsub hy)
  have hw := kernel_terminal_worldline_moment_le S hS (a₀ := a) (b₀ := b)
    (θ := T₂ - s ^ 2 / 16) (b := T₂) (R := Real.exp (-(n ^ 2 / 4)) * (s / 40))
    (Λ := 2 * n ^ 2 / s ^ 2)
    (by linarith only [hs2]) (by positivity) hK0 hcarrier hreg hg
    (by linarith only [ha, hT₂.1, hs2]) (by linarith only [hb, hT₂.2]) x hRic K hK T₁ hT₁
  have e1 : Real.sqrt (T₂ - (T₂ - s ^ 2 / 16)) = s / 4 := by
    rw [show T₂ - (T₂ - s ^ 2 / 16) = (s / 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have e2 : Real.exp (-(n ^ 2 / 4)) * (s / 40) / (s / 4) = Real.exp (-(n ^ 2 / 4)) / 10 := by
    field_simp
    ring
  have e3 : 2 * n ^ 2 / s ^ 2 * (T₂ - (T₂ - s ^ 2 / 16)) = n ^ 2 / 8 := by
    field_simp
    ring
  rw [e1, e2, e3] at hw
  have hsq : Real.sqrt (T₂ - T₁) ≤ s / 4 := by
    rw [← e1]
    exact Real.sqrt_le_sqrt (by linarith only [hT₁.1])
  exact hw.trans (mul_le_mul_of_nonneg_left hsq (gramOscLocationConstGen_pos _).le)

/-- Every point of the large cylinder `d_t(q, x) < 19s/20`, `|t' - t| ≤ s²/16` has conjugate
kernel `W1`-close to the kernel of the center at the earlier time `t - s²/8`. -/
theorem gramOsc_cylinder_wasserstein_le_gen {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {K : KernelFunction M} {a b : ℝ} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hcarrier : Icc a b ⊆ D.carrier) (hreg : Ioo a b ⊆ D.regular)
    (hn : 0 < Module.finrank ℝ E) {q x : M} {t s t' : ℝ} (hs : 0 < s)
    (hRicBall : ∀ r ∈ Icc (t - s ^ 2 / 8) (t + s ^ 2 / 16), ∀ y,
      riemannianEDistOf (S.base.metric t) x y < ENNReal.ofReal (s / 40) →
        Real.sqrt (normSq0S (S.base.metric r) y 2 (S.ricciAt r y)) ≤
          2 * (Module.finrank ℝ E : ℝ) ^ 2 / s ^ 2)
    (hx : riemannianEDistOf (S.base.metric t) q x < ENNReal.ofReal (19 * s / 20))
    (ha : a ≤ t - s ^ 2 / 8) (hb : t + s ^ 2 / 16 ≤ b)
    (ht' : t' ∈ Icc (t - s ^ 2 / 16) (t + s ^ 2 / 16)) :
    (riemannianWassersteinOne (S.base.metric (t - s ^ 2 / 8))
      (conjugateKernelProbability S.base.metric K hK ha (sub_le_self t (by positivity))
        (show t ≤ b by linarith only [hb, sq_nonneg s]) q)
      (conjugateKernelProbability S.base.metric K hK ha
        (show t - s ^ 2 / 8 ≤ t' by linarith only [ht'.1, sq_nonneg s])
        (show t' ≤ b by linarith only [hb, ht'.2]) x)).toReal ≤
      gramOscTransportConstGen (Module.finrank ℝ E) * s := by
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
        gramOscLocationConstGen (Module.finrank ℝ E) * (s / 4) := by
    rcases le_total t' t with h | h
    · have hm := hK.wassersteinOne_two_poles_toReal_mono hg ha hut' h htb le_rfl ht'b
        (hSRle ht'b) x x
      rw [conjugateKernelProbability_self] at hm
      exact hm.trans (gramOsc_terminal_wasserstein_le_gen S hS hK hg
        hcarrier hreg hn hs hRicBall ha hb (T₂ := t) (T₁ := t')
        ⟨by linarith only [hs2], by linarith only [hs2]⟩ ⟨ht'.1, h⟩)
    · have hm := hK.wassersteinOne_two_poles_toReal_mono hg ha hut le_rfl htb h ht'b
        (hSRle htb) x x
      rw [conjugateKernelProbability_self] at hm
      have hT := gramOsc_terminal_wasserstein_le_gen S hS hK hg
        hcarrier hreg hn hs hRicBall ha hb (T₂ := t') (T₁ := t) ht'
        ⟨by linarith only [ht'.2], h⟩
      rw [riemannianWassersteinOne_comm (S.base.metric t)
        (conjugateKernelProbability S.base.metric K hK (ha.trans hut) h ht'b x)
        (Measure.dirac x).toProbabilityMeasure] at hT
      exact hm.trans hT
  have htri := riemannianWassersteinOne_toReal_triangle (S.base.metric (t - s ^ 2 / 8))
    (conjugateKernelProbability S.base.metric K hK ha hut htb q)
    (conjugateKernelProbability S.base.metric K hK ha hut htb x)
    (conjugateKernelProbability S.base.metric K hK ha hut' ht'b x)
  have he : 19 * s / 20 + gramOscLocationConstGen (Module.finrank ℝ E) * (s / 4) =
      gramOscTransportConstGen (Module.finrank ℝ E) * s := by
    unfold gramOscTransportConstGen
    ring
  calc
    _ ≤ _ := htri
    _ ≤ _ := add_le_add hP1' hP2
    _ = _ := he

end RicciFlow.Bamler.Structure
