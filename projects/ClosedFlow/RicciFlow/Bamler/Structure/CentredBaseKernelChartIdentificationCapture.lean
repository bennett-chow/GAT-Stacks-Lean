/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredBaseKernelChartIdentificationChildren
import RicciFlow.Bamler.Structure.LimitRowRegularScaleOverPointLimitProved
import RicciFlow.Bamler.Structure.LimitRowRegularScaleSliceVarying

/-! # Pointwise capture of the chart points by regular points (half of (β-i-a)), proved

Bamler II, arXiv:2008.09298v2, Theorem 9.31(a) (limits of points with `r_Rm ≥ r` and a potential
bound lie in `ℛ`); Bamler III, arXiv:2009.03243v2, lines 7123–7125.

`centredBaseKernelChartSeqCapture` proves `CentredBaseKernelChartSeqCaptureStatement`: along every
subsequence, every sequence of points of the compact `K` has chart images that subconverge within
`C`, at the slice time `s`, to a regular chart point of the limit.

*Proof.* `Lc.radius_lower` and `Lc.density_lower` (at `σ = 0`) give, from some row on, the
regular-scale floors `r_Rm ≥ ρ` and `f ≤ ρ⁻¹` at `(Lc.chart x, T + s)` for `x ∈ K`
(`f = -log K - (n/2) log(4π(-s))` and `K ≥ c`). Dropping the first rows, the proved
`limitRowRegularScaleSubconverge'` (age `-s`) gives a subsequence and a limit point within `C`,
and the proved `limitRowRegularScaleLimitSlice'` puts it in `ℛ_s`, i.e. in the image of a regular
chart at time `s`.

No `hBoot`, Box210 nullity, `Thm214Nash`, `NoncollapsedRFLimit*`, all-`φ` or all-`Δ` input.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open Bamler Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
attribute [local instance] borelOf

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Pointwise capture (the pointwise half of (β-i-a)).** Binders of
`CentredBaseKernelChartSliceIdentificationStatement`. For every subsequence `κ₁` and every
sequence `xₙ ∈ K` there are a further subsequence `κ₂`, a regular chart `c₁` with
`s ∈ c₁.times` and a point `y₁` such that the row points `Lc.chart x_{κ₂ n}` at time `s`
converge within `C` to `c₁(y₁, s)` along `κ ∘ κ₁ ∘ κ₂`. -/
def CentredBaseKernelChartSeqCaptureStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)], Module.finrank ℝ E = 4 →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (e : ℕ → E ≃L[ℝ] EuclideanSpace ℝ (Fin 4))
    (y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ) (w : ∀ i, ℝ → (X i).data.M → ℝ≥0∞)
    (T₀ : ℕ → ℝ) (L : ℕ → ℝ≥0∞)
    (z : ∀ i, RegularTimeTwoScalarFiber (n := 2)
      (fun t => ((X i).data.S.base.metric t).transContinuousLinearEquiv (e i))
      (y i 0) (y i 1) (w i) (T₀ i) (L i))
    (p : ∀ i, (X i).data.M) (B : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (δ D : ℕ → ℝ)
    (h : CentredPastRows A X e y w T₀ L z p B δ D) (Y : ℝ) (hent : h.PoleEntropy Y)
    (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u}
      (fun o => (limitRowFamily (h.limitRow Y hent) φ R o).flow) (Iic (0 : ℝ))),
    IsLimitRowSlabLimit (h.limitRow Y hent) φ R C →
    ∀ κ : ℕ → ℕ, StrictMono κ →
    ∀ (c : R.flow.RegularChart) (s : ℝ), s ∈ c.times → s < -1 / 2 →
    ∀ Lc : SliceConvergence (h.limitRow Y hent) φ s (c.metric s),
    ∀ K : Set c.Carrier, IsCompact K →
    ∀ κ₁ : ℕ → ℕ, StrictMono κ₁ → ∀ xs : ℕ → c.Carrier, (∀ n, xs n ∈ K) →
    ∃ κ₂ : ℕ → ℕ, StrictMono κ₂ ∧
      ∃ (c₁ : R.flow.RegularChart) (hs₁ : s ∈ c₁.times) (y₁ : c₁.Carrier),
        CentredLimitPointsConverge C (κ ∘ (κ₁ ∘ κ₂)) (fun _ => s)
          (fun n => Lc.chart (κ (κ₁ (κ₂ n))) (xs (κ₂ n))) (c₁.toSpaceTime (y₁, ⟨s, hs₁⟩))

/-- **Pointwise capture, proved.** -/
theorem centredBaseKernelChartSeqCapture :
    CentredBaseKernelChartSeqCaptureStatement.{u} E := by
  intro _ _ A X e y w T₀ L z p B δ D h Y hent φ R C hlim κ hκ c s _ hs' Lc K hK κ₁ hκ₁ xs hxs
  have htol := h.limitRow_tolerance_tendsto Y hent
  obtain ⟨r, hr, hrad⟩ := Lc.radius_lower K hK
  obtain ⟨η, hη, cK, hcK, hden⟩ := Lc.density_lower K hK
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hrad.and hden)
  -- the potential bound from the kernel floor
  set M : ℝ := -Real.log cK -
    (Module.finrank ℝ E : ℝ) / 2 * Real.log (4 * Real.pi * (-s)) with hM
  set ρ : ℝ := min r (|M| + 1)⁻¹ with hρ
  have hρpos : 0 < ρ := lt_min hr (inv_pos.2 (by positivity))
  have hρinv : M ≤ ρ⁻¹ := by
    have h1 : ρ ≤ (|M| + 1)⁻¹ := min_le_right _ _
    have h2 : (|M| + 1) ≤ ρ⁻¹ := by
      rw [← inv_inv (|M| + 1)]
      exact inv_anti₀ hρpos h1
    linarith [le_abs_self M]
  let κ'' : ℕ → ℕ := fun k => κ (κ₁ (k + N))
  have hκ'' : StrictMono κ'' := fun a b hab => hκ (hκ₁ (by omega))
  let x : ∀ k, ((h.limitRow Y hent) (φ (κ'' k))).M := fun k =>
    Lc.chart (κ (κ₁ (k + N))) (xs (k + N))
  have hfloor : ∀ k,
      ((h.limitRow Y hent) (φ (κ'' k))).RegularScaleFloor' ((fun _ => -s) k) ρ (x k) := by
    intro k
    have hge : N ≤ κ (κ₁ (k + N)) :=
      (Nat.le_add_left N k).trans ((hκ.comp hκ₁).id_le (k + N))
    obtain ⟨h1, h2⟩ := hN _ hge
    have hx := hxs (k + N)
    beta_reduce
    rw [LimitRow.RegularScaleFloor', sub_neg_eq_add]
    refine ⟨?_, ?_⟩
    · exact (ENNReal.ofReal_le_ofReal (min_le_left r _)).trans (h1 _ hx)
    · have hk := h2 0 ⟨by linarith, by linarith⟩ _ hx
      rw [add_zero] at hk
      have hlog := Real.log_le_log hcK hk
      unfold kernelPotential
      rw [show ((h.limitRow Y hent) (φ (κ'' k))).T -
        (((h.limitRow Y hent) (φ (κ'' k))).T + s) = -s by ring]
      refine le_trans ?_ hρinv
      linarith
  -- subconvergence within `C`, and regularity of the limit
  obtain ⟨κ₃, hκ₃, q, hq⟩ := limitRowRegularScaleSubconverge' (E := E) Y (h.limitRow Y hent) htol
    φ R C hlim (-s) (by linarith) ρ hρpos κ'' hκ'' (fun _ => -s) tendsto_const_nhds x hfloor
  obtain ⟨zz, hzz⟩ := limitRowRegularScaleLimitSlice' (E := E) Y (h.limitRow Y hent) htol
    φ R C hlim (-s) (by linarith) ρ hρpos (κ'' ∘ κ₃) (hκ''.comp hκ₃) (fun _ => -s)
    tendsto_const_nhds
    (fun k => x (κ₃ k)) (fun k => hfloor (κ₃ k)) q hq
  have hqeq : ((zz.1 : R.flow.regularPart) : R.flow.SpaceTime) = q := hzz
  have hzt : ((((zz.1 : R.flow.regularPart) : R.flow.SpaceTime)).time : ℝ) = -(-s) := zz.2.1
  obtain ⟨c₁, -, ⟨⟨y₁, τ⟩, hτ⟩⟩ := (zz.1).2
  have hτs : (τ : ℝ) = s := by
    have h1 := congrArg (fun q : R.flow.SpaceTime => (q.time : ℝ)) hτ
    change (τ : ℝ) = (((zz.1 : R.flow.regularPart) : R.flow.SpaceTime).time : ℝ) at h1
    rw [h1, hzt, neg_neg]
  have hs₁ : s ∈ c₁.times := hτs ▸ τ.2
  refine ⟨fun n => κ₃ n + N, fun a b hab => Nat.add_lt_add_right (hκ₃ hab) N, c₁, hs₁, y₁, ?_⟩
  have hpair : ((y₁, ⟨s, hs₁⟩) : c₁.Carrier × c₁.times) = (y₁, τ) :=
    Prod.ext rfl (Subtype.ext hτs.symm)
  rw [hpair, hτ, hqeq]
  obtain ⟨xs', hxs', hc⟩ := hq
  exact ⟨xs', fun n => ⟨(hxs' n).1.trans (neg_neg s), (hxs' n).2⟩, hc⟩

end RicciFlow.Bamler.Structure
