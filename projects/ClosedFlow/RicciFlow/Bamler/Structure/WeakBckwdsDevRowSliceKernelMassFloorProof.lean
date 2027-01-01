/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceQuantityOfLocal
import RicciFlow.Bamler.Structure.LimitRowBackwardBallChartCaptureProof
import RicciFlow.Bamler.Structure.WeakBckwdsDevRowSliceChartCaptureProof

/-! # The conjugate kernel mass floor on small slice balls, over a volume child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `eq_q_infty_idenitities` (l.5753), at the
row level; Bamler II, arXiv:2009.03244v2, Theorem 9.31 (smooth convergence on `ℛ*`).

* `LimitRow.ofReal_mul_le_sliceKernelMeasure` (proved): at a slice `T + σ < T`, if
  `K(p, T; ·, T + σ) ≥ c₀` on a measurable `B` and `|B|_{g(T + σ)} ≥ v`, then `ν_σ(B) ≥ c₀ v`
  (`ν_σ` has density `K(p, T; ·, T + σ)` against `dg(T + σ)`).
* child `LimitRowBackwardBallVolumeFloorStatement` (open): in the situation of
  `LimitRowBackwardBallChartCaptureStatement`, small backward slice balls about the captured
  points have a volume floor.
* `weakBckwdsDevRowSliceKernelMassFloor'_of_volume` (proved over the child): the frozen
  `WeakBckwdsDevRowSliceKernelMassFloorStatement'`. The glued maps `Dg`
  (`limitRowSlab_nonempty_mapsAlong''`), the chart `c`, the compact `Q ⊆ ℛ*` and the capture of
  `p m` (`limitRowSliceChartCaptureAtRegular`); the proved backward ball capture
  (`limitRowBackwardBallChartCapture`) puts every point of `B_σ(p m, ρ_K)` in `Dg.map (Q)` at
  time `σ`, where the kernel floor `Dg.density_lower` (shift `0`) gives `K ≥ c₀`; the child gives
  `|B_σ(p m, ρ)| ≥ v`, and `c = c₀ v`.

No `Thm214Nash`, `hBoot`, `Box210`, all-`φ` or all-`Δ` hypothesis, no `ℛ = ℛ*`, and neither
worldline persistence, forward non-death, `SurvivalFloorExit*`,
`CodimTwoWorldlineEndpointRadiusFloor*` nor the static-limit times clause is a binder of any
statement here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : MeasurableSpace Z.M := borel _
private local instance {Y : ℝ} (Z : LimitRow.{u} E Y) : BorelSpace Z.M := ⟨rfl⟩

/-- **Kernel floor times volume floor.** At a slice `T + σ < T` of a limit row, a kernel floor
`K(p, T; ·, T + σ) ≥ c₀` on a measurable `B` and a volume floor `|B|_{g(T + σ)} ≥ v` give
`ν_{p, T; T + σ}(B) ≥ c₀ v`. -/
theorem LimitRow.ofReal_mul_le_sliceKernelMeasure {Y : ℝ} (Z : LimitRow.{u} E Y) {σ c₀ v : ℝ}
    (hσ : σ < 0) {B : Set Z.M} (hB : MeasurableSet B) (hc₀ : 0 ≤ c₀)
    (hK : ∀ x ∈ B, c₀ ≤ Z.K Z.p Z.T x (Z.T + σ))
    (hv : ENNReal.ofReal v ≤ sliceVolume Z.S.base.metric (Z.T + σ) B) :
    ENNReal.ofReal (c₀ * v) ≤ Z.sliceKernelMeasure σ B := by
  have hlt : Z.T + σ < Z.T := by linarith
  rw [LimitRow.sliceKernelMeasure, conjugateKernelMeasure_of_lt _ _ hlt, withDensity_apply _ hB]
  calc ENNReal.ofReal (c₀ * v)
      ≤ ENNReal.ofReal c₀ * sliceVolume Z.S.base.metric (Z.T + σ) B := by
        rw [ENNReal.ofReal_mul hc₀]
        gcongr
    _ = ∫⁻ _ in B, ENNReal.ofReal c₀ ∂sliceVolume Z.S.base.metric (Z.T + σ) := by
        rw [setLIntegral_const]
    _ ≤ _ := setLIntegral_mono' hB fun x hx => ENNReal.ofReal_le_ofReal (hK x hx)

variable (E) in
/-- **Child (J-vol): small backward slice balls about captured points have a volume floor.** In
the situation of `LimitRowBackwardBallChartCaptureStatement` (glued maps `Dg` along the whole
sequence, a regular chart `c` with an interior chart time `t₀ ∈ (w, 0)`, a neighbourhood `V'` of
`q₀` and `ε > 0` with `c(V' × [t₀ - ε, t₀ + ε]) ⊆ Q`, `Q ⊆ ℛ*` compact, and row points `p m`
with `s m → t₀` which are eventually `Dg.map (κ m) c(q', s m)` with `q'` in any prescribed
neighbourhood of `q₀`): there is `ρ₀ > 0` such that for every `ρ ∈ (0, ρ₀]` there is `v > 0`
with, eventually, `|{x : d_{g(T + σ)}(p m, x) < ρ}|_{g(T + σ)} ≥ v` for `σ ∈ [s m - ρ, s m]`.

*Why true (route).* As in the proof of `limitRowBackwardBallChartCapture`: in an atlas chart
`c'` at `q₀`, a coordinate ball `B(w₀, 2ε₀)` about `(t₀, c' q₀)` lies in the chart region of
`ℛ*`; `joint_metric` gives `λ |v|² ≤ Ψ_m^σ* g(T + σ)(v, v) ≤ Λ |v|²` there, eventually
(`chartLower` and its upper analogue), and the worldline step (`chartField`) writes
`p m = Ψ_m(σ, z'ₘ)` with `z'ₘ` near `c' q₀`. For `r = ρ / (2 √Λ)` the slice map sends the
coordinate ball `B(z'ₘ, r)` injectively (`injOn`) into `B_σ(p m, ρ)`, and its image has volume
`∫_{B(z'ₘ, r)} √det(Ψ_m^σ* g) ≥ λ^{n/2} ωₙ rⁿ` (`dim_eq`). Alternatively Bamler I `HKThmNLC`
(`LimitRow.ofReal_le_sliceVolume_ball_of_slabRadius_nash`) from the curvature-radius floor
`radius_lower` on `Q` and a Nash floor at `(p m, σ)`.

*Refute check.* Static flat rows with `Dg` the identity: `|B(p m, ρ)| = ωₙ ρⁿ`. A volume floor
uniform in `ρ` is false (`ρ → 0`), so `v` depends on `ρ`. -/
def LimitRowBackwardBallVolumeFloorStatement : Prop :=
  ∀ [NeZero (Module.finrank ℝ E)] {Y : ℝ} (Z : ℕ → LimitRow.{u} E Y),
    Tendsto (fun i => (Z i).tolerance) atTop (𝓝 0) →
  ∀ (φ : ℕ → ℕ) (R : MetricFlowPair.{u} (Iic (0 : ℝ)))
    (C : MetricFlow.Correspondence.{u, u} (fun o => (limitRowFamily Z φ R o).flow)
      (Iic (0 : ℝ))),
    IsLimitRowSlabLimit Z φ R C → ∀ (M : ℕ) (w : ℝ),
    Setting (limitRowWindow Z φ R M w) (limitRowWindowCorrespondence Z φ R C M w)
      (∅ ∩ Ioo w 0) (bamlerHn (Module.finrank ℝ E)) →
  ∀ (hI : ∀ o, (limitRowWindow Z φ R M w o).times.OrdConnected)
    (hIn : ∀ o, (limitRowWindow Z φ R M w o).times.Nontrivial)
    (hcompat : RegularPartsCompatible (limitRowWindow Z φ R M w))
    (Dg : LimitRowSpacetimeMapsAlong' Z φ R C M w hI hIn hcompat id)
    (c : R.flow.RegularChart) (q₀ : c.Carrier) (t₀ : ℝ), t₀ ∈ interior c.times →
    t₀ ∈ Ioo w 0 → ∀ V' ∈ 𝓝 q₀, ∀ ε : ℝ, 0 < ε → ∀ Q : Set R.flow.SpaceTime, IsCompact Q →
    Q ⊆ limitRowStar Z φ R C M w hI hIn hcompat →
    (∀ q' ∈ V', ∀ (τ : ℝ) (hτ : τ ∈ c.times), |τ - t₀| ≤ ε →
      c.toSpaceTime (q', ⟨τ, hτ⟩) ∈ Q) →
    ∀ κ : ℕ → ℕ, StrictMono κ → ∀ (s : ℕ → ℝ) (p : ∀ m, (Z (φ (κ m))).M),
    Tendsto s atTop (𝓝 t₀) →
    (∀ V ∈ 𝓝 q₀, ∀ᶠ m in atTop, ∃ q' ∈ V, ∃ hτ : s m ∈ c.times,
      p m = Dg.map (κ m) (c.toSpaceTime (q', ⟨s m, hτ⟩))) →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioc 0 ρ₀, ∃ v : ℝ, 0 < v ∧ ∀ᶠ m in atTop,
      ∀ σ ∈ Icc (s m - ρ) (s m),
        ENNReal.ofReal v ≤ sliceVolume (Z (φ (κ m))).S.base.metric ((Z (φ (κ m))).T + σ)
          ((Z (φ (κ m))).sliceBall (p m) σ ρ)

/-- **The conjugate kernel mass floor on small slice balls over the volume child** (the frozen
`WeakBckwdsDevRowSliceKernelMassFloorStatement'`; see the module docstring). -/
theorem weakBckwdsDevRowSliceKernelMassFloor'_of_volume
    (hvol : LimitRowBackwardBallVolumeFloorStatement.{u} E) :
    WeakBckwdsDevRowSliceKernelMassFloorStatement'.{u} E := by
  intro _ n hn hn2 Y X D ε y U ψ h t L ξ hξ hD φ R C hlim M hlt hS _ _ _ z hz κ p hκ hconv
  have htol := (h.comp (L.strictMono.comp hξ).tendsto_atTop).limitRow_tolerance_tendsto hD
  have hI := hS.ordConnected_times
  have hIn := limitRowWindow_nontrivial (by norm_num) hlt hS
  have hcompat := hS.regularPartsCompatible'
  obtain ⟨Dg⟩ := limitRowSlab_nonempty_mapsAlong'' htol hlim hlt hS hI hIn hcompat
  have hzw : ((z : R.flow.SpaceTime).time : ℝ) ∈ Ioo (-3 : ℝ) 0 :=
    ⟨by linarith [hz.1], hz.2⟩
  obtain ⟨c, q₀, ht₀, -, V', hV', ε', hε', Q, hQc, hQs, -, hVQ, hcap⟩ :=
    limitRowSliceChartCaptureAtRegular htol hlim hS hI hIn hcompat Dg z.2 hzw hκ hconv
  obtain ⟨ρK, hρK, hball⟩ := limitRowBackwardBallChartCapture (E := E) _ htol φ R C hlim M
    (-3) hS hI hIn hcompat Dg.toLimitRowSpacetimeMapsAlong' c q₀ _ ht₀ hzw V' hV' ε' hε' Q hQc
    hQs hVQ κ hκ _ p tendsto_const_nhds hcap
  obtain ⟨ρV, hρV, hV⟩ := hvol _ htol φ R C hlim M (-3) hS hI hIn hcompat
    Dg.toLimitRowSpacetimeMapsAlong' c q₀ _ ht₀ hzw V' hV' ε' hε' Q hQc hQs hVQ κ hκ _ p
    tendsto_const_nhds hcap
  obtain ⟨η, hη, c₀, hc₀, hk⟩ := Dg.density_lower Q hQc hQs
  refine ⟨min ρK ρV, lt_min hρK hρV, fun ρ hρ => ?_⟩
  have hρρK : ρ ≤ ρK := hρ.2.trans (min_le_left _ _)
  obtain ⟨v, hv, hvev⟩ := hV ρ ⟨hρ.1, hρ.2.trans (min_le_right _ _)⟩
  refine ⟨c₀ * v, mul_pos hc₀ hv, ?_⟩
  filter_upwards [hball, hvev, hκ.tendsto_atTop.eventually hk] with m hb hvm hkm σ hσ
  have hσK : σ ∈ Icc (((z : R.flow.SpaceTime).time : ℝ) - ρK) ((z : R.flow.SpaceTime).time : ℝ) :=
    ⟨by linarith [hσ.1], hσ.2⟩
  refine LimitRow.ofReal_mul_le_sliceKernelMeasure _ (by linarith [hσ.2, hz.2])
    (LimitRow.measurableSet_sliceBall _ _ _ _) hc₀.le ?_ (hvm σ hσ)
  intro x hx
  have hx' : riemannianEDistOf ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).S.base.metric
      ((weakBckwdsDevSlabRows h L hξ hD (φ (κ m))).T + σ)) (p m) x < ENNReal.ofReal ρK :=
    lt_of_lt_of_le hx (ENNReal.ofReal_le_ofReal hρρK)
  obtain ⟨θ, hθQ, hθt, rfl⟩ := hb σ hσK x hx'
  have h0 := hkm 0 ⟨by linarith, by linarith⟩ θ hθQ
  rw [add_zero, hθt] at h0
  exact h0

end RicciFlow.Bamler.Structure
