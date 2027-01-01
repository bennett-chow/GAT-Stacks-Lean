/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitSingularSliceNull
import RicciFlow.Bamler.Structure.BadRowLimitParabolicMass
import RicciFlow.Bamler.Entropy.BasicProperties
import RicciFlow.Bamler.Entropy.NashLowerTransport
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # The pole parabolic mass bound on a noncollapsed `𝔽`-limit

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_nu_Pstar_bound` (l.4668–4673), for
the pole measure `ν_{x_∞;t}` of a general noncollapsed `𝔽`-limit (`NoncollapsedFLimit`).

* `pointedNashEntropy_ge_of_noncollapsed_on`: the Nash entropy lower bound at an earlier time
  `t`, from the bound `𝒩_{x,T}(τ₀) ≥ -Y₀` of `IsNoncollapsed`. If `T - t ≤ τ₀` it is
  monotonicity in the scale; otherwise it is the two-scale comparison (Bamler I, Corollary 5.11)
  with the scalar lower bound `R ≥ -n / (2(s - α))` from a finite past time `α < t`.
* `noncollapsedPoleParabolicMass`: the frozen `NoncollapsedPoleParabolicMassStatement E`.
  Lower the base time `a` below `t`, discard a finite prefix so that every row contains a fixed
  past time `α < a`, view each row as a solution on its own time domain, and apply the proved
  factory `exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal NNReal Topology

universe u uE
namespace RicciFlow.Bamler.Structure

section Nash

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The loss in the Nash entropy lower bound at the time `t`, from the scale `τ₀` below the
pole time `T`, with the scalar lower bound coming from the past time `α < t`. -/
def poleNashLoss (n : ℕ) (α t T τ₀ : ℝ) : ℝ :=
  (n : ℝ) / 2 * Real.log (max 1 ((T - t) / τ₀ *
    (1 - (2 * (-(n : ℝ) / (2 * (t - α))) / (n : ℝ)) * (T - t - τ₀))))

theorem poleNashLoss_nonneg (n : ℕ) (α t T τ₀ : ℝ) : 0 ≤ poleNashLoss n α t T τ₀ :=
  mul_nonneg (by positivity) (Real.log_nonneg (le_max_left _ _))

variable [NeZero (Module.finrank ℝ E)]

/-- **The Nash entropy lower bound at an earlier time.** A lower bound `-Y₀` for the pointed
Nash entropy at the scale `τ₀` gives the lower bound `-(Y₀ + loss)` at every time `t ∈ (α, T)`,
when `[α, T]` and `T - τ₀` are times of the flow. -/
theorem pointedNashEntropy_ge_of_noncollapsed_on
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ} {K : KernelFunction M}
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn g J)
    (hK : IsEvolvingHeatKernelOn g J K) (hJ : OrdConnected J)
    {α t T τ₀ Y₀ : ℝ} (hαt : α < t) (htT : t < T) (hτ₀ : 0 < τ₀)
    (hα : α ∈ J) (hT : T ∈ J) (h0 : T - τ₀ ∈ J) (x : M)
    (hN : -Y₀ ≤ pointedNashEntropy g K (T - τ₀) T x) :
    -(Y₀ + poleNashLoss (Module.finrank ℝ E) α t T τ₀) ≤ pointedNashEntropy g K t T x := by
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hloss := poleNashLoss_nonneg (Module.finrank ℝ E) α t T τ₀
  rcases le_or_gt (T - τ₀) t with hc | hc
  · have hlt : T - τ₀ < T := by linarith
    have hw : Icc (T - τ₀) T ⊆ J := hJ.out h0 hT
    let D := RealTimeInterval.closed (T - τ₀) T hlt.le
    let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
    have hS : IsSolutionOn S :=
      (hflow.mono hw).isSolutionOn_of_ordConnected ordConnected_Icc hlt (fun _ h => h)
    have hg : MetricFamilyLocallySmoothOn g (T - τ₀) T :=
      metricFamilyLocallySmoothOn_of_locallySmoothOn hflow.metric_local_extension hw
    have h := pointedNashEntropy_ge_of_reference_le S hS (hK _ _ hlt hw) hg le_rfl
      (fun _ h => h) (fun _ h => h) hn le_rfl hc htT x hN
    linarith
  · have : Nonempty M := ⟨x⟩
    have hd : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast hn
    have hαT : α < T := hαt.trans htT
    have hwα : Icc α T ⊆ J := hJ.out hα hT
    let D := RealTimeInterval.closed α T hαT.le
    let S : SolutionOn (I := I) (M := M) D := { base := { metric := g } }
    have hS : IsSolutionOn S :=
      (hflow.mono hwα).isSolutionOn_of_ordConnected ordConnected_Icc hαT (fun _ h => h)
    let Rmin : ℝ := -(Module.finrank ℝ E : ℝ) / (2 * (t - α))
    have hR : ∀ s ∈ Icc (T - (T - t)) (T - τ₀), ∀ y,
        Rmin ≤ metricScalarAt (g s) y := by
      intro s hs y
      have hts : t ≤ s := by simpa only [sub_sub_cancel] using hs.1
      have hαs : α < s := hαt.trans_le hts
      have hh := scalar_lower_bound_from_finite_past (M := M) S hS hαs
        (fun r hr => ⟨hr.1.le, hr.2.trans (hs.2.trans (by linarith))⟩)
        (fun r hr => ⟨hr.1, hr.2.trans_le (hs.2.trans (by linarith))⟩) y
      have hle : (Module.finrank ℝ E : ℝ) / (2 * (s - α)) ≤
          (Module.finrank ℝ E : ℝ) / (2 * (t - α)) :=
        div_le_div_of_nonneg_left hd.le (by linarith) (by linarith)
      have hsc : S.scalar s y = metricScalarAt (g s) y := rfl
      rw [hsc, neg_div] at hh
      change -(Module.finrank ℝ E : ℝ) / (2 * (t - α)) ≤ _
      rw [neg_div]
      linarith
    have hP := pointedNashBasicProperties_on_interval hflow hK htT (hJ.out
      (hJ.out hα hT ⟨hαt.le, htT.le⟩) hT) x
    obtain ⟨hpos, hlow, -⟩ := hP.two_scale τ₀ (T - t) Rmin hτ₀ (by linarith) le_rfl hR
    rw [sub_sub_cancel] at hlow
    have hlog : Real.log ((T - t) / τ₀ * (1 - 2 * Rmin / (Module.finrank ℝ E : ℝ) *
        (T - t - τ₀))) ≤ Real.log (max 1 ((T - t) / τ₀ *
          (1 - 2 * Rmin / (Module.finrank ℝ E : ℝ) * (T - t - τ₀)))) :=
      Real.log_le_log hpos (le_max_right _ _)
    have hloss' : poleNashLoss (Module.finrank ℝ E) α t T τ₀ =
        (Module.finrank ℝ E : ℝ) / 2 * Real.log (max 1 ((T - t) / τ₀ *
          (1 - 2 * Rmin / (Module.finrank ℝ E : ℝ) * (T - t - τ₀)))) := rfl
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity :
      (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) / 2)
    rw [hloss']
    linarith

end Nash

/-! ## The noncollapsed `𝔽`-limit -/

section Limit

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- The time domain of a row as a real time interval whose regular times are its interior. -/
def ClosedPointedRicciSequence.rowInterval (S : ClosedPointedRicciSequence.{u} E) (k : ℕ) :
    RealTimeInterval where
  carrier := S.domain k
  regular := interior (S.domain k)
  initial := S.time
  initial_mem := (S.isGreatest k).1
  regular_subset := interior_subset
  regular_isOpen := isOpen_interior
  regular_mem_nhds := fun h => mem_interior_iff_mem_nhds.1 h

/-- **`Lem_nu_Pstar_bound` (l.4668–4673) for the pole measure of a noncollapsed `𝔽`-limit**:
the frozen `NoncollapsedPoleParabolicMassStatement E`. -/
theorem noncollapsedPoleParabolicMass : NoncollapsedPoleParabolicMassStatement.{u} E := by
  intro S τ₀ Y₀ hnc L t htT a ha σ hσ
  have hfull : L.times ⊆ L.limit.times := L.setting.fullyDefined none
  have hsub : L.limit.times ⊆ L.times := L.limit.subset
  have hmemL : ∀ c : ℝ, c ∈ L.times ↔ c ≤ S.time ∧
      ∃ s < c, ∀ᶠ k in atTop, s ∈ S.domain (L.subsequence k) := by
    intro c
    rw [L.times_eq]
    rfl
  obtain ⟨-, s₀, hs₀t, hs₀ev⟩ := (hmemL t).1 (hsub t.2)
  have hbt : (s₀ + t) / 2 < t := by linarith
  have hb : (s₀ + t) / 2 ∈ L.limit.times :=
    hfull ((hmemL _).2 ⟨by linarith, s₀, by linarith, hs₀ev⟩)
  have ha' : min a ((s₀ + t) / 2) ∈ L.limit.times := by
    rcases min_choice a ((s₀ + t) / 2) with h | h <;> rw [h]
    exacts [ha, hb]
  have hat : min a ((s₀ + t) / 2) < t := (min_le_right _ _).trans_lt hbt
  obtain ⟨-, α, hαa, hαev⟩ := (hmemL _).1 (hsub ha')
  obtain ⟨N, hN⟩ := eventually_atTop.1 hαev
  have hslab : ∀ k, Icc α S.time ⊆ S.domain (L.subsequence (k + N)) := fun k =>
    (S.ordConnected _).out (hN (k + N) (Nat.le_add_left N k)) (S.isGreatest _).1
  have hnash : ∀ k, -(Y₀ + poleNashLoss (Module.finrank ℝ E) α t S.time τ₀) ≤
      pointedNashEntropy (S.metric (L.subsequence (k + N))) (S.kernel (L.subsequence (k + N)))
        t S.time (S.pole (L.subsequence (k + N))) := fun k =>
    pointedNashEntropy_ge_of_noncollapsed_on (S.isRicciFlowOn _) (S.isKernel _)
      (S.ordConnected _) (hαa.trans hat) htT hnc.1 (hslab k ⟨le_rfl, by linarith⟩)
      (S.isGreatest _).1 (hnc.2.1 _) _ (hnc.2.2 _)
  let φ : ℕ → ℕ := fun k => L.subsequence (k + N)
  let D : ℕ → RealTimeInterval := fun k => S.rowInterval (φ k)
  let Sk : ∀ k, SolutionOn (I := 𝓘(ℝ, E)) (M := S.M (φ k)) (D k) :=
    fun k => ⟨⟨S.metric (φ k)⟩⟩
  have hconv := L.setting.converges.varyingSubsequence (ψ := fun k => k + N)
    (tendsto_add_atTop_nat N)
  let b' := min a ((s₀ + t) / 2)
  let Cm := RicciFlow.Bamler.Volume.transportSliceKernelMassConstant (Module.finrank ℝ E)
    (Y₀ + poleNashLoss (Module.finrank ℝ E) α t S.time τ₀) (S.time - t) (t - b')
    ((S.time - t) / 2) 3 2 3 1
  have key : L.times.OrdConnected → L.limit.times.OrdConnected → b' ∈ L.limit.times →
      ∀ {Hc : ℝ≥0}, L.limit.flow.IsHConcentrated Hc → ∀ w : L.limit.times, (t : ℝ) < w →
      ∀ z : L.limit.flow.SpaceTime, b' + σ ≤ (z.time : ℝ) →
      ∀ s : L.limit.times, (s : ℝ) ∈ Icc (t : ℝ) t → ∀ r : ℝ≥0, (r : ℝ) ^ 2 ≤ σ / 4 →
        ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ L.limit.times,
          (L.limit.conjugate.probability s : Measure (L.limit.flow.Slice s))
            {y | (⟨s, y⟩ : L.limit.flow.SpaceTime) ∈
              L.limit.flow.parabolicNeighborhood z r (r ^ 2) (r ^ 2) hb} ≤
            ENNReal.ofReal (Cm * (r : ℝ) ^ Module.finrank ℝ E) :=
    apply_of_family_eq (exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point
    (M := fun k => S.M (φ k)) (D := D) Sk (fun k => S.ordConnected (φ k))
    (fun _ => subset_rfl) (fun k => S.isRicciFlowOn (φ k)) (K := fun k => S.kernel (φ k))
    (fun k => S.isKernel (φ k)) (T := S.time) (a := min a ((s₀ + t) / 2)) (u := t) (v := t)
    (Y := Y₀ + poleNashLoss (Module.finrank ℝ E) α t S.time τ₀)
    (L := S.time - t) (δ := t - min a ((s₀ + t) / 2)) (m := S.time - t)
    (fun k => S.isGreatest (φ k)) (fun k => (Icc_subset_Icc_left hαa.le).trans (hslab k))
    le_rfl (sub_pos.2 hat) le_rfl le_rfl (sub_pos.2 htT) le_rfl hσ (fun k => S.pole (φ k))
    hnash (𝓐 := L.times) (J := {S.time}) L.limit)
    (varyingReindex L.correspondence (fun k => k + N)) hconv (fun o => by cases o <;> rfl)
  refine ⟨max Cm 1, lt_max_of_lt_right one_pos, ?_⟩
  intro q hq r hr
  obtain ⟨hb, hle⟩ := key (L.setting.ordConnected none) (L.ordConnected none) ha'
    (L.setting.hConcentrated none) ⟨S.time, hfull L.times_greatest.1⟩ htT q
    (by linarith [min_le_left a ((s₀ + t) / 2)]) t ⟨le_rfl, le_rfl⟩ r hr
  exact ⟨hb, hle.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))⟩

end Limit

end RicciFlow.Bamler.Structure
