/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.MixedLogarithmicMassBound
import RicciFlow.Analysis.Complex.SemipositiveDivisorCutoff

/-!
Uniform local mixed logarithmic capacity from C0-bounded smooth psh potentials.
The same divisor cutoff is used for native mixed and physical energies.
-/
noncomputable section
open Set MeasureTheory Filter ContinuousAlternatingMap
open scoped ContDiff Topology BigOperators
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.MixedMass
open DifferentialGeometry.ComplexDifferential.MixedLocalMass
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.Kahler
namespace DifferentialGeometry.ComplexDifferential.MixedLogCapacity

/-- Only actual smoothness, semipositivity and C0 bounds; no mass/energy conclusion. -/
def PshFamily {d m : ℕ} (Ω : Set (Model d)) (R : ℝ)
    (u : Fin m → Model d → ℝ) (A : Fin m → ℝ) : Prop :=
  (∀ i, ContDiffOn ℝ ∞ (u i) Ω) ∧ (∀ i, IsPSHOn (u i) Ω) ∧
  (∀ i, 0 ≤ A i) ∧ (∀ i x, x ∈ Metric.closedBall 0 R → |u i x| ≤ A i)

/-- Fixed spatial localization, including points of the coordinate divisor. -/
def localCut (n : ℕ) (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : Model (n + 2)) where
  rIn := r / 2
  rOut := r
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- A positive scale chosen from the index, independently of all potentials. -/
def epsilon (k : ℕ) : ℝ := Real.exp (-4 * ((k : ℝ) + 1))

/-- No second cutoff profile: this is literally the accepted ambient divisorCut. -/
def cut (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) : Model (n + 2) → ℝ :=
  Semipositive.divisorCut (coordinate n) (fun _ => 0) (localCut n r hr) k

/-- The original compact spatial test's actual recovery error. -/
def error (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) : Model (n + 2) → ℝ :=
  fun x => cut n r hr k x - localCut n r hr x

/-- Distinct native ddC factors; no supplied positive weight or energy witness. -/
def energyWeight {n : ℕ} (u : Fin (n + 1) → Model (n + 2) → ℝ) :
    Model (n + 2) → RealForm (n + 2) (2 * (n + 1)) :=
  mixedField (fun i => ddC (u i))

/-- The original open subtype, with its original topology and Borel structure. -/
def regular (n : ℕ) (Ω : TopologicalSpace.Opens (Model (n + 2))) :
    TopologicalSpace.Opens (Model (n + 2)) :=
  Semipositive.regularDomain Ω (coordinate n) (coordinate n).contDiff.contDiffOn

/-- Linear-scale positive spike, cutoff mass and logarithmic energy are PRODUCED from C0.
This is not the epsilon-uniform untruncated logarithmic-energy claim. -/
def LogSpikeContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Set (Model (n + 2))), IsOpen Ω → Metric.closedBall 0 R ⊆ Ω →
    ∀ (u : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily Ω R u A →
      let T := energyWeight u
      let χ := localCut n r hr
      (∀ x ∈ Ω, PositiveWeight (T x)) ∧
      (∀ x ∈ Ω, _root_.extDeriv T x = 0) ∧
      ∀ k : ℕ,
        epsilon k ∈ Ioc (0 : ℝ) (1 / 4) ∧
        Integrable (ClosedForm.positiveMass T χ (coordinate n) (fun _ => 0) (epsilon k)) volume ∧
        Integrable (ClosedForm.cutoffMass T χ (coordinate n) (fun _ => 0) (epsilon k)) volume ∧
        Integrable (fun x => χ x ^ 2 * weightedEnergy T (MixedLogMass.ell n (epsilon k)) x)
          volume ∧
        0 ≤ (∫ x, ClosedForm.positiveMass T χ (coordinate n) (fun _ => 0) (epsilon k) x ∂volume) ∧
        (∫ x, ClosedForm.positiveMass T χ (coordinate n) (fun _ => 0) (epsilon k) x ∂volume) ≤
          C * ((k : ℝ) + 1) * ∏ i, A i ∧
        (∫ x, ClosedForm.cutoffMass T χ (coordinate n) (fun _ => 0) (epsilon k) x ∂volume) ≤
          C * ((k : ℝ) + 1) * ∏ i, A i ∧
        (∫ x, χ x ^ 2 * weightedEnergy T (MixedLogMass.ell n (epsilon k)) x ∂volume) ≤
          C * ((k : ℝ) + 1) * ∏ i, A i

/-- The SAME existing cutoff sequence has explicit uniform rates for distinct-factor
mixed mass and actual native differential energy; no target approximation is an input. -/
def CapacityContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
      (∀ k, ContDiff ℝ ∞ (cut n r hr k) ∧ HasCompactSupport (cut n r hr k) ∧
        tsupport (cut n r hr k) ⊆ Metric.closedBall 0 r ∩ {x | coordinate n x ≠ 0}) ∧
      (∀ k x, 0 ≤ cut n r hr k x ∧ cut n r hr k x ≤ localCut n r hr x) ∧
      (∀ x : Model (n + 2), coordinate n x ≠ 0 →
        ∀ᶠ k in atTop, cut n r hr k x = localCut n r hr x) ∧
      (∀ (k : ℕ) x, CoordinateLog.rawLog n x ≤ (k : ℝ) + 1 → coordinate n x ≠ 0 →
        cut n r hr k x = localCut n r hr x) ∧
      (∀ (k : ℕ) x, 2 * ((k : ℝ) + 1) ≤ CoordinateLog.rawLog n x →
        cut n r hr k x = 0) ∧
    ∀ (Ω : Set (Model (n + 2))), IsOpen Ω → Metric.closedBall 0 R ⊆ Ω →
      (∀ (u : Fin (n + 2) → Model (n + 2) → ℝ) (A : Fin (n + 2) → ℝ),
        PshFamily Ω R u A →
        (∀ k,
          Integrable (fun x => error n r hr k x ^ 2 * MixedLogMass.density u x) volume ∧
          0 ≤ (∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x ∂volume) ∧
          (∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x ∂volume) ≤
            C / ((k : ℝ) + 1) * ∏ i, A i) ∧
        Tendsto (fun k => ∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x ∂volume)
          atTop (𝓝 0)) ∧
      (∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (B : Fin (n + 1) → ℝ),
        PshFamily Ω R v B →
        (∀ k,
          Integrable (weightedEnergy (energyWeight v) (error n r hr k)) volume ∧
          0 ≤ (∫ x, weightedEnergy (energyWeight v) (error n r hr k) x ∂volume) ∧
          (∫ x, weightedEnergy (energyWeight v) (error n r hr k) x ∂volume) ≤
            C / ((k : ℝ) + 1) * ∏ i, B i) ∧
        Tendsto (fun k => ∫ x, weightedEnergy (energyWeight v) (error n r hr k) x ∂volume)
          atTop (𝓝 0))

/-- The same cuts and rates for an ACTUAL native metric with the specified potential.
The metric is input geometry; no form-domain, desired energy or approximation is supplied.
The constant is chosen before the potential, its bound, the open domain and the metric. -/
def PhysicalContract : Prop :=
  ∀ (n : ℕ) (r R : ℝ) (hr : 0 < r), r < R → R ≤ 1 / 2 →
    ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : TopologicalSpace.Opens (Model (n + 2))),
      Metric.closedBall (0 : Model (n + 2)) R ⊆ (Ω : Set (Model (n + 2))) →
    ∀ (v : Model (n + 2) → ℝ) (A : ℝ),
      ContDiffOn ℝ ∞ v Ω → IsPSHOn v Ω → 0 ≤ A →
      (∀ x ∈ Metric.closedBall 0 R, |v x| ≤ A) →
    ∀ g : LocalMetric (n + 1) (regular n Ω), Hermitian g →
      (∀ x ∈ (regular n Ω : Set (Model (n + 2))), fundamentalForm g x = ddC v x) →
      let U := regular n Ω
      let μ := physicalMeasure g
      (∀ k,
        Integrable (fun x : U => error n r hr k x ^ 2) μ ∧
        Integrable (fun x : U => physicalEnergy g (error n r hr k) x) μ ∧
        (∫ x : U, error n r hr k x ^ 2 ∂μ) ≤
          C * A ^ (n + 2) / ((k : ℝ) + 1) ∧
        (∫ x : U, physicalEnergy g (error n r hr k) x ∂μ) ≤
          C * A ^ (n + 1) / ((k : ℝ) + 1)) ∧
      Tendsto (fun k => ∫ x : U, error n r hr k x ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k => ∫ x : U, physicalEnergy g (error n r hr k) x ∂μ) atTop (𝓝 0)

/-- Full proposed producer: actual scale-dependent spike control, uniform local capacity,
and its SAME native physical metric/volume realization. -/
def FullContract : Prop := LogSpikeContract ∧ CapacityContract ∧ PhysicalContract

end DifferentialGeometry.ComplexDifferential.MixedLogCapacity

namespace DifferentialGeometry.ComplexDifferential.MixedLogCapacity

/-- The distinct actual ddC factors give a smooth native mixed weight. -/
theorem energyWeight_contDiffOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContDiffOn ℝ ∞ (energyWeight u) Ω :=
  contDiffOn_mixedField (fun i => contDiffOn_ddC hΩ (hu i))

/-- Closedness is produced from the potentials, not assumed for their weight. -/
theorem energyWeight_closed {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) {x : Model (n + 2)} (hx : x ∈ Ω) :
    _root_.extDeriv (energyWeight u) x = 0 :=
  extDeriv_mixedField_eq_zero hΩ (fun i => contDiffOn_ddC hΩ (hu i))
    (fun i _y hy => extDeriv_ddC hΩ (hu i) hy) hx

/-- Semipositivity of every distinct factor yields positivity of the energy weight. -/
theorem energyWeight_positive {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ}
    (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) (hp : ∀ i, IsPSHOn (u i) Ω)
    {x : Model (n + 2)} (hx : x ∈ Ω) : PositiveWeight (energyWeight u x) :=
  positiveWeight_mixed (fun i => ddC (u i) x)
    (fun i => ⟨MixedLocalMass.ddC_comp_complexJ ((hu i).contDiffAt (hΩ.mem_nhds hx)),
      hp i x hx⟩)


/-- Every fixed scale is positive and at most one quarter. -/
theorem epsilon_mem_Ioc (k : ℕ) : epsilon k ∈ Ioc (0 : ℝ) (1 / 4) := by
  refine ⟨Real.exp_pos _, ?_⟩
  have h : (4 : ℝ) ≤ Real.exp (4 * ((k : ℝ) + 1)) := by
    have he := Real.add_one_le_exp (4 * ((k : ℝ) + 1))
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  calc
    epsilon k = (Real.exp (4 * ((k : ℝ) + 1)))⁻¹ := by
      unfold epsilon
      rw [show -4 * ((k : ℝ) + 1) = -(4 * ((k : ℝ) + 1)) by ring, Real.exp_neg]
    _ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h
    _ = 1 / 4 := by norm_num

/-- The regularized positive logarithm is the actual additional psh mixed factor. -/
def logFactor (n : ℕ) (ε : ℝ) : Model (n + 2) → ℝ :=
  fun x => Real.log (weightedNorm (coordinate n) (fun _ => 0) x + ε)

/-- Its curvature is exactly the already constructed native regularized remainder. -/
theorem ddC_logFactor (n : ℕ) (ε : ℝ) (x : Model (n + 2)) :
    ddC (logFactor n ε) x = regularizedCurvature (coordinate n) (fun _ => 0) ε x := by
  change ddC (fun y => Real.log (weightedNorm (coordinate n) (fun _ => 0) y + ε)) x = _
  simp [regularizedCurvature]

/-- No epsilon-dependent Hessian bound is assumed for the additional logarithmic factor. -/
theorem logFactor_psh (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (logFactor n ε) ∧ IsPSHOn (logFactor n ε) univ := by
  refine ⟨contDiffOn_univ.mp (contDiffOn_log_weightedNorm_add
    (coordinate n).contDiff.contDiffOn contDiffOn_const hε), ?_⟩
  intro x _ v
  rw [ddC_logFactor]
  exact regularizedCurvature_nonneg isOpen_univ (coordinate n).contDiff.contDiffOn
    contDiffOn_const hε (mem_univ x) v

/-- On the fixed ball the regularized negative logarithm lies between zero and 4(k+1). -/
theorem ell_bounds {n : ℕ} {R : ℝ} (hR : R ≤ 1 / 2) (k : ℕ)
    {x : Model (n + 2)} (hx : x ∈ Metric.closedBall 0 R) :
    0 ≤ MixedLogMass.ell n (epsilon k) x ∧
      MixedLogMass.ell n (epsilon k) x ≤ 4 * ((k : ℝ) + 1) := by
  have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  have hz : ‖coordinate n x‖ ≤ 1 / 2 := (PiLp.norm_apply_le x 0).trans (hxR.trans hR)
  have he := epsilon_mem_Ioc k
  have hpos : 0 < ‖coordinate n x‖ ^ 2 + epsilon k := add_pos_of_nonneg_of_pos (sq_nonneg _) he.1
  have hle : ‖coordinate n x‖ ^ 2 + epsilon k ≤ 1 := by
    nlinarith [norm_nonneg (coordinate n x), he.2]
  have hlog := Real.log_le_log he.1 (le_add_of_nonneg_left (sq_nonneg ‖coordinate n x‖))
  rw [epsilon, Real.log_exp] at hlog
  change -4 * ((k : ℝ) + 1) ≤ Real.log (‖coordinate n x‖ ^ 2 + epsilon k) at hlog
  simp only [MixedLogMass.ell, logPotential, weightedNorm, neg_zero, Real.exp_zero,
    one_mul, Complex.normSq_eq_norm_sq]
  exact ⟨neg_nonneg.mpr (Real.log_nonpos hpos.le hle), by linarith⟩

/-- The added psh factor has a C0 bound linear in the cutoff index. -/
theorem logFactor_bound {n : ℕ} {R : ℝ} (hR : R ≤ 1 / 2) (k : ℕ)
    {x : Model (n + 2)} (hx : x ∈ Metric.closedBall 0 R) :
    |logFactor n (epsilon k) x| ≤ 4 * ((k : ℝ) + 1) := by
  have h := ell_bounds hR k hx
  have he : logFactor n (epsilon k) x = -MixedLogMass.ell n (epsilon k) x := by
    simp [logFactor, MixedLogMass.ell, logPotential]
  rw [he, abs_neg, abs_of_nonneg h.1]
  exact h.2

/-- The literal mixed top form with one added factor is its native trace. -/
theorem density_cons_eq_trace {n : ℕ} (f : Model (n + 2) → ℝ)
    (u : Fin (n + 1) → Model (n + 2) → ℝ) (x : Model (n + 2)) :
    MixedLogMass.density (Fin.cons f u) x = weightedTrace (energyWeight u x) (ddC f x) := by
  simp only [MixedLogMass.density, mixedMass, mixedField, mixedWedge,
    Fin.cons_zero, Fin.cons_succ, energyWeight]
  rfl

/-- The original divisor cutoff is smooth and compactly supported off the coordinate divisor. -/
theorem cut_smooth_support (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ContDiff ℝ ∞ (cut n r hr k) ∧ HasCompactSupport (cut n r hr k) ∧
    tsupport (cut n r hr k) ⊆ Metric.closedBall 0 r ∩ {x | coordinate n x ≠ 0} := by
  let χ := localCut n r hr
  have h := Semipositive.divisorCut_support isOpen_univ
    (coordinate n).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.hasCompactSupport (subset_univ _) k
  refine ⟨Semipositive.contDiff_divisorCut isOpen_univ
    (coordinate n).contDiff.contDiffOn contDiffOn_const χ.contDiff (subset_univ _) k,
    h.1, ?_⟩
  intro x hx
  have hm := h.2 hx
  have hm1 := hm.1
  rw [χ.tsupport_eq] at hm1
  exact ⟨hm1, hm.2.2⟩

/-- Bounds are inherited by the same cutoff, including its literal value on the divisor. -/
theorem cut_bounds (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) (x : Model (n + 2)) :
    0 ≤ cut n r hr k x ∧ cut n r hr k x ≤ localCut n r hr x :=
  Semipositive.divisorCut_bounds _ _ _ (fun _ => (localCut n r hr).nonneg) k x

/-- At every regular point the full sequence eventually recovers the fixed spatial test. -/
theorem cut_eventually_eq (n : ℕ) (r : ℝ) (hr : 0 < r) {x : Model (n + 2)}
    (hx : coordinate n x ≠ 0) : ∀ᶠ k in atTop, cut n r hr k x = localCut n r hr x :=
  Semipositive.divisorCut_eventually_eq _ _ _ hx

/-- Below the lower logarithmic threshold the literal cutoff equals its spatial factor. -/
theorem cut_eq_of_log_le (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) (x : Model (n + 2))
    (hlog : CoordinateLog.rawLog n x ≤ (k : ℝ) + 1) (hx : coordinate n x ≠ 0) :
    cut n r hr k x = localCut n r hr x := by
  have h : logLimit (coordinate n) (fun _ => 0) x / ((k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity), ← CoordinateLog.rawLog_eq_logLimit]
    exact hlog
  simp only [cut, Semipositive.divisorCut, Semipositive.divisorProfile, ite_eq_right hx,
    Analysis.CutoffProfile.one_of_le_one h, mul_one]

/-- At and beyond the upper threshold the literal cutoff is zero. -/
theorem cut_eq_zero_of_log_ge (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) (x : Model (n + 2))
    (hlog : 2 * ((k : ℝ) + 1) ≤ CoordinateLog.rawLog n x) :
    cut n r hr k x = 0 := by
  classical
  by_cases hx : coordinate n x = 0
  · simp only [cut, Semipositive.divisorCut, Semipositive.divisorProfile, ite_eq_left hx, mul_zero]
  · have h : 2 ≤ logLimit (coordinate n) (fun _ => 0) x / ((k : ℝ) + 1) := by
      rw [le_div_iff₀ (by positivity), ← CoordinateLog.rawLog_eq_logLimit]
      exact hlog
    simp only [cut, Semipositive.divisorCut, Semipositive.divisorProfile, ite_eq_right hx,
      Analysis.CutoffProfile.zero_of_two_le h, mul_zero]


private theorem localCut_support (n : ℕ) (r : ℝ) (hr : 0 < r) :
    tsupport (localCut n r hr : Model (n + 2) → ℝ) = Metric.closedBall 0 r :=
  (localCut n r hr).tsupport_eq

private theorem localCut_subset {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    {Ω : Set (Model (n + 2))} (hb : Metric.closedBall 0 R ⊆ Ω) :
    tsupport (localCut n r hr : Model (n + 2) → ℝ) ⊆ Ω := by
  rw [localCut_support]
  exact (Metric.closedBall_subset_closedBall hR.le).trans hb

/-- The positive logarithmic spike has a linear scale bound from the C0 mixed-mass theorem. -/
theorem positive_spike_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ} {A : Fin (n + 1) → ℝ}
    (hu : PshFamily Ω R u A) (k : ℕ) :
    Integrable (ClosedForm.positiveMass (energyWeight u) (localCut n r hr)
      (coordinate n) (fun _ => 0) (epsilon k)) volume ∧
    0 ≤ (∫ x, ClosedForm.positiveMass (energyWeight u) (localCut n r hr)
      (coordinate n) (fun _ => 0) (epsilon k) x) ∧
    (∫ x, ClosedForm.positiveMass (energyWeight u) (localCut n r hr)
      (coordinate n) (fun _ => 0) (epsilon k) x) ≤
      (4 * MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2) *
        ((k : ℝ) + 1) * ∏ i, A i := by
  let s := MixedLogMass.middle r R
  have hrs : r < s := (MixedLogMass.middle_between hR).1
  have hsR : s < R := (MixedLogMass.middle_between hR).2
  let χ := localCut n r hr
  let T := energyWeight u
  let f := logFactor n (epsilon k)
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons f u
  let A' : Fin (n + 2) → ℝ := Fin.cons (4 * ((k : ℝ) + 1)) A
  have he := epsilon_mem_Ioc k
  have hfs := logFactor_psh n he.1
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases hfs.1.contDiffOn (fun i => hu.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => hfs.2 x (mem_univ x)) (fun i => hu.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases
    (by change 0 ≤ 4 * ((k : ℝ) + 1); positivity) (fun i => hu.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i :=
    Fin.cases (fun _ hx => logFactor_bound hR1 k hx) (fun i => hu.2.2.2 i)
  have hmass := MixedLogMass.regularized_mass (hr.trans hrs) hsR hR1 hΩ hb
    hws hwp A' hA' hwB he
  have hgreen := ClosedForm.regularized_energy hΩ (energyWeight_contDiffOn hΩ hu.1)
    (fun _ hx => energyWeight_closed hΩ hu.1 hx)
    (fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx)
    (coordinate n).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.contDiff χ.hasCompactSupport (localCut_subset hr hR hb) he.1
  let P := ClosedForm.positiveMass T χ (coordinate n) (fun _ => 0) (epsilon k)
  have hi : Integrable P := hgreen.2.2.1
  have hs : tsupport (χ : Model (n + 2) → ℝ) ⊆ Metric.ball 0 s := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hrs
  have hzero (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 s) : P x = 0 := by
    have hxχ : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hy => hx (hs hy))
    simp only [P, ClosedForm.positiveMass, hxχ, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hpn : ∀ x, 0 ≤ P x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 s
    · have hxΩ := hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx))
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _)) (hgreen.1 x hxΩ)
    · rw [hzero x hx]
  refine ⟨hi, integral_nonneg hpn, ?_⟩
  have hdom : ∀ x ∈ Metric.ball 0 s, P x ≤
      MixedLogMass.ell n (epsilon k) x * MixedLogMass.density w x := by
    intro x hx
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx)
    have hℓ := (ell_bounds hR1 k hxR).1
    have htr := hgreen.1 x (hb hxR)
    have hχ2 : χ x ^ 2 ≤ 1 := by nlinarith [χ.nonneg (x := x), χ.le_one (x := x)]
    have hd : MixedLogMass.density w x =
        weightedTrace (T x) (regularizedCurvature (coordinate n) (fun _ => 0) (epsilon k) x) := by
      rw [show w = Fin.cons f u from rfl, density_cons_eq_trace, ddC_logFactor]
    rw [hd]
    change χ x ^ 2 * |MixedLogMass.ell n (epsilon k) x| * _ ≤ _
    rw [abs_of_nonneg hℓ]
    nlinarith [mul_nonneg hℓ htr]
  calc
    (∫ x, P x) = ∫ x in Metric.ball 0 s, P x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ x in Metric.ball 0 s, MixedLogMass.ell n (epsilon k) x *
        MixedLogMass.density w x :=
      setIntegral_mono_on hi.integrableOn hmass.1 measurableSet_ball hdom
    _ ≤ MixedLogMass.bound n s R (hr.trans hrs) hsR * ∏ i, A' i := hmass.2.2
    _ = _ := by simp only [A', Fin.prod_cons]; ring

private theorem wedge_one_apply {n : ℕ} (α β : RealForm n 1) (u v : Model n) :
    (α ∧[ℝ] β) ![u, v] = α ![u] * β ![v] - α ![v] * β ![u] := by
  classical
  have hp : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [wedge_product_eq_alternatization, MultilinearMap.alternatization_apply, hp]
  have hn : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  rw [Finset.sum_insert (by simpa using hn :
    (1 : Equiv.Perm (Fin 2)) ∉
      ({Equiv.swap (0 : Fin 2) 1} : Finset (Equiv.Perm (Fin 2)))), Finset.sum_singleton]
  simp only [MultilinearMap.domDomCongr_apply, ContinuousMultilinearMap.coe_coe]
  simp only [Nat.factorial_one, mul_one, Nat.cast_one, inv_one, Nat.reduceAdd,
    Equiv.Perm.sign_one, Equiv.Perm.coe_one, id_eq, one_smul, Fin.isValue,
    Equiv.Perm.sign_swap', zero_ne_one, ↓reduceIte, Units.neg_smul, smul_eq_mul, one_mul]
  change tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) ![u, v] -
    tensorProductMap α β (ContinuousLinearMap.mul ℝ ℝ) (![u, v] ∘ Equiv.swap 0 1) = _
  rw [tensorProductMap_apply, tensorProductMap_apply]
  have h0 : ![u, v] ∘ Fin.castAdd 1 = ![u] := by ext i; fin_cases i; rfl
  have h1 : ![u, v] ∘ Fin.natAdd 1 = ![v] := by ext i; fin_cases i; rfl
  have h2 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.castAdd 1 = ![v] := by
    ext i; fin_cases i; simp
  have h3 : (![u, v] ∘ Equiv.swap 0 1) ∘ Fin.natAdd 1 = ![u] := by
    ext i; fin_cases i; simp
  rw [h0, h1, h2, h3]
  rfl

private theorem dCMap_eval {n : ℕ} (p : Model n →L[ℝ] ℝ) (v : Fin 1 → Model n) :
    dCMap n p v = -p (complexJ n (v 0)) / 2 := by
  simp [dCMap, ofSubsingletonLIE, ContinuousLinearMap.compL, ContinuousLinearMap.flip]
  ring

private theorem pair_form_apply {n : ℕ} (p q : Model n →L[ℝ] ℝ) (u v : Model n) :
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
      dCMap n q) ![u, v] = (-p u * q (complexJ n v) + p v * q (complexJ n u)) / 2 := by
  rw [wedge_one_apply]
  have he (w : Model n) :
      (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ![w] = p w := rfl
  rw [he, he, dCMap_eval, dCMap_eval]
  simp only [Matrix.cons_val_zero]
  ring

private theorem pair_form_compJ {n : ℕ} (p q : Model n →L[ℝ] ℝ) :
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
      dCMap n q).compContinuousLinearMap (complexJ n) =
    ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) q) ∧[ℝ]
      dCMap n p) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, compContinuousLinearMap_apply]
  have hj : ((complexJ n) ∘ ![v 0, v 1]) =
      ![complexJ n (v 0), complexJ n (v 1)] := by ext i; fin_cases i <;> rfl
  rw [hj]
  change ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℝ) (0 : Fin 1) p) ∧[ℝ]
    dCMap n q) ![complexJ n (v 0), complexJ n (v 1)] = _
  rw [pair_form_apply, pair_form_apply, complexJ_complexJ, complexJ_complexJ]
  simp only [map_neg]
  ring


/-- A fixed smooth compact test has a geometry-only energy bound against every positive weight. -/
theorem compact_energy_bound {n : ℕ} {χ : Model (n + 1) → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (T : RealForm (n + 1) (2 * n)), PositiveWeight T →
      ∀ x, weightedPair T (fderiv ℝ χ x) (fderiv ℝ χ x) ≤
        D * weightedTrace T (omega (n + 1)) := by
  let q : Model (n + 1) → RealForm (n + 1) 2 := fun x =>
    (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1) (fderiv ℝ χ x)) ∧[ℝ] dCMap (n + 1) (fderiv ℝ χ x)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ χ) := hχ.fderiv_right (by simp)
  have hq : ContDiff ℝ ∞ q :=
    (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff.comp₂
      ((ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
        (0 : Fin 1)).toContinuousLinearMap.contDiff.comp hdf)
      ((dCMap (n + 1)).contDiff.comp hdf)
  have hsub : tsupport q ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hn
    have hd := fderiv_of_notMem_tsupport ℝ hn
    exact hx (by simp [q, hd, ← wedge_productL_apply])
  have hqc : HasCompactSupport q := hc.of_isClosed_subset (isClosed_tsupport q) hsub
  obtain ⟨D, hD⟩ := hq.continuous.bounded_above_of_compact_support hqc
  refine ⟨2 * max D 1, by positivity, ?_⟩
  intro T hT x
  have ht := abs_weightedTrace_le hT (pair_form_compJ (fderiv ℝ χ x) (fderiv ℝ χ x))
  have hp : 0 ≤ weightedTrace T (omega (n + 1)) := hT.2 _ (omega_comp_complexJ _)
    (fun w => by rw [omega_diagonal]; positivity)
  have hqx : ‖q x‖ ≤ max D 1 := (hD x).trans (le_max_left _ _)
  change weightedPair T (fderiv ℝ χ x) (fderiv ℝ χ x) ≤ _
  change |weightedTrace T (q x)| ≤ ‖q x‖ * weightedTrace T (omega (n + 1)) at ht
  unfold weightedPair
  change 2 * weightedTrace T (q x) ≤ _
  nlinarith [le_abs_self (weightedTrace T (q x)), mul_le_mul_of_nonneg_right hqx hp]

private theorem quadratic_ddC {d : ℕ} (x : Model d) :
    ddC (fun y : Model d => ‖y‖ ^ 2) x = (2 : ℝ) • omega d := by
  ext v
  have hv : v = ![v 0,v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, omega, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    ddC_apply, ddC_apply, fderiv_norm_sq]
  have hh (y : Model d) : fderiv ℝ (2 • ⇑(innerSL ℝ (E := Model d))) y =
      2 • innerSL ℝ := (2 • innerSL ℝ (E := Model d)).fderiv
  rw [hh x, hh 0]
  simp only [smul_eq_mul]
  ring

private theorem quadratic_psh (d : ℕ) : IsPSHOn (fun y : Model d => ‖y‖ ^ 2) univ := by
  intro x _ w
  rw [ddC_norm_sq]
  positivity


private theorem cutoff_mass_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {D : ℝ} (hD : 0 < D)
    (hbound : ∀ (T : RealForm (n + 2) (2 * (n + 1))), PositiveWeight T → ∀ x,
      weightedPair T (fderiv ℝ (localCut n r hr) x) (fderiv ℝ (localCut n r hr) x) ≤
        D * weightedTrace T (omega (n + 2)))
    {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω) (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 1) → Model (n + 2) → ℝ} {A : Fin (n + 1) → ℝ}
    (hu : PshFamily Ω R u A) (k : ℕ) :
    Integrable (ClosedForm.cutoffMass (energyWeight u) (localCut n r hr)
      (coordinate n) (fun _ => 0) (epsilon k)) volume ∧
    (∫ x, ClosedForm.cutoffMass (energyWeight u) (localCut n r hr)
      (coordinate n) (fun _ => 0) (epsilon k) x) ≤
      (4 * D * MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2) *
        ((k : ℝ) + 1) * ∏ i, A i := by
  let s := MixedLogMass.middle r R
  have hrs : r < s := (MixedLogMass.middle_between hR).1
  have hsR : s < R := (MixedLogMass.middle_between hR).2
  let χ := localCut n r hr
  let T := energyWeight u
  let q : Model (n + 2) → ℝ := fun x => ‖x‖ ^ 2
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons q u
  let A' : Fin (n + 2) → ℝ := Fin.cons 1 A
  have he := epsilon_mem_Ioc k
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases (contDiff_id.norm_sq ℝ).contDiffOn (fun i => hu.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => quadratic_psh (n + 2) x (mem_univ x)) (fun i => hu.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases (by change (0 : ℝ) ≤ 1; norm_num)
    (fun i => hu.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i := by
    refine Fin.cases ?_ (fun i => hu.2.2.2 i)
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change |‖x‖ ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  have hmass := MixedLogMass.regularized_mass (hr.trans hrs) hsR hR1 hΩ hb
    hws hwp A' hA' hwB he
  have hgreen := ClosedForm.regularized_energy hΩ (energyWeight_contDiffOn hΩ hu.1)
    (fun _ hx => energyWeight_closed hΩ hu.1 hx)
    (fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx)
    (coordinate n).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.contDiff χ.hasCompactSupport (localCut_subset hr hR hb) he.1
  let F := ClosedForm.cutoffMass T χ (coordinate n) (fun _ => 0) (epsilon k)
  have hi : Integrable F := hgreen.2.2.2.2.1
  have hs : tsupport (χ : Model (n + 2) → ℝ) ⊆ Metric.ball 0 s := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_ball hrs
  have hzero (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 s) : F x = 0 := by
    have hd := fderiv_of_notMem_tsupport ℝ (fun hy => hx (hs hy))
    simp only [F, ClosedForm.cutoffMass, weightedEnergy, hd, weightedPair_zero_left, mul_zero]
  let c : ℝ := 4 * ((k : ℝ) + 1) * D
  have hdom : ∀ x ∈ Metric.ball 0 s, F x ≤
      c * (MixedLogMass.ell n (epsilon k) x * MixedLogMass.density w x) := by
    intro x hx
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx)
    have hp := energyWeight_positive hΩ hu.1 hu.2.1 (hb hxR)
    have hℓ := ell_bounds hR1 k hxR
    have htr : 0 ≤ weightedTrace (T x) (omega (n + 2)) :=
      hp.2 _ (omega_comp_complexJ _) (fun v => by rw [omega_diagonal]; positivity)
    have hE : 0 ≤ weightedEnergy T χ x := weightedPair_nonneg hp _
    have hEb : weightedEnergy T χ x ≤ D * weightedTrace (T x) (omega (n + 2)) :=
      hbound (T x) hp x
    have hd : MixedLogMass.density w x = 2 * weightedTrace (T x) (omega (n + 2)) := by
      rw [show w = Fin.cons q u from rfl, density_cons_eq_trace, quadratic_ddC, weightedTrace_smul]
    have htrd : weightedTrace (T x) (omega (n + 2)) ≤ MixedLogMass.density w x := by
      rw [hd]; linarith
    have hsq : MixedLogMass.ell n (epsilon k) x ^ 2 ≤
        4 * ((k : ℝ) + 1) * MixedLogMass.ell n (epsilon k) x := by nlinarith [hℓ.1, hℓ.2]
    change MixedLogMass.ell n (epsilon k) x ^ 2 * weightedEnergy T χ x ≤ _
    calc
      _ ≤ (4 * ((k : ℝ) + 1) * MixedLogMass.ell n (epsilon k) x) *
          weightedEnergy T χ x := mul_le_mul_of_nonneg_right hsq hE
      _ ≤ (4 * ((k : ℝ) + 1) * MixedLogMass.ell n (epsilon k) x) *
          (D * weightedTrace (T x) (omega (n + 2))) :=
        mul_le_mul_of_nonneg_left hEb (mul_nonneg (by positivity) hℓ.1)
      _ ≤ (4 * ((k : ℝ) + 1) * MixedLogMass.ell n (epsilon k) x) *
          (D * MixedLogMass.density w x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrd hD.le)
          (mul_nonneg (by positivity) hℓ.1)
      _ = _ := by dsimp [c]; ring
  refine ⟨hi, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 s, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
    _ ≤ ∫ x in Metric.ball 0 s, c * (MixedLogMass.ell n (epsilon k) x *
        MixedLogMass.density w x) :=
      setIntegral_mono_on hi.integrableOn (hmass.1.const_mul c) measurableSet_ball hdom
    _ = c * ∫ x in Metric.ball 0 s, MixedLogMass.ell n (epsilon k) x *
        MixedLogMass.density w x := integral_const_mul _ _
    _ ≤ c * (MixedLogMass.bound n s R (hr.trans hrs) hsR * ∏ i, A' i) :=
      mul_le_mul_of_nonneg_left hmass.2.2 (by dsimp [c]; positivity)
    _ = _ := by simp only [A', Fin.prod_cons, one_mul]; dsimp [c]; ring

/-- Native Green's estimate yields the full scale-dependent logarithmic mass family. -/
theorem log_spike : LogSpikeContract := by
  intro n r R hr hR hR1
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound (localCut n r hr).contDiff
    (localCut n r hr).hasCompactSupport
  let B := MixedLogMass.bound n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2
  have hB : 0 < B := MixedLogMass.bound_pos _ _ _ hR1
  refine ⟨20 * B * (1 + D), by positivity, ?_⟩
  intro Ω hΩ hb u A hu
  refine ⟨(fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx),
    (fun _ hx => energyWeight_closed hΩ hu.1 hx), ?_⟩
  intro k
  have hp := positive_spike_bound hr hR hR1 hΩ hb hu k
  have hc := cutoff_mass_bound hr hR hR1 hD hDb hΩ hb hu k
  let χ := localCut n r hr
  have hG := ClosedForm.regularized_energy hΩ (energyWeight_contDiffOn hΩ hu.1)
    (fun _ hx => energyWeight_closed hΩ hu.1 hx)
    (fun _ hx => energyWeight_positive hΩ hu.1 hu.2.1 hx)
    (coordinate n).contDiff.contDiffOn (ψ := fun _ => 0) contDiffOn_const
    χ.contDiff χ.hasCompactSupport (localCut_subset hr hR hb) (epsilon_mem_Ioc k).1
  have hz : ClosedForm.curvatureMass (energyWeight u) χ (coordinate n)
      (fun _ => 0) (epsilon k) = 0 := by
    ext x
    simp [ClosedForm.curvatureMass, weightedTrace, topCoeff, ← wedge_productL_apply]
  have hE := hG.2.2.2.2.2.2.2.2.2
  rw [hz] at hE
  simp only [Pi.zero_apply, integral_zero, add_zero] at hE
  have hprod : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hu.2.2.1 i)
  have hnonneg : 0 ≤ B * (((k : ℝ) + 1) * ∏ i, A i) := by positivity
  have hnonnegD : 0 ≤ B * D * (((k : ℝ) + 1) * ∏ i, A i) := by positivity
  refine ⟨epsilon_mem_Ioc k, hp.1, hc.1, hG.2.1, hp.2.1, ?_, ?_, ?_⟩
  · have hp' := hp.2.2
    change _ ≤ 4 * B * ((k : ℝ) + 1) * ∏ i, A i at hp'
    nlinarith
  · have hc' := hc.2
    change _ ≤ 4 * D * B * ((k : ℝ) + 1) * ∏ i, A i at hc'
    nlinarith
  · have hp' := hp.2.2
    change _ ≤ 4 * B * ((k : ℝ) + 1) * ∏ i, A i at hp'
    have hc' := hc.2
    change _ ≤ 4 * D * B * ((k : ℝ) + 1) * ∏ i, A i at hc'
    dsimp only [χ, MixedLogMass.ell] at hE ⊢
    nlinarith

private theorem local_continuous_of_tsupport {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {u : Model n → ℝ} (hu : ContinuousOn u Ω)
    (hs : tsupport u ⊆ Ω) : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ tsupport u
  · exact (hu x (hs hx)).continuousAt (hΩ.mem_nhds (hs hx))
  · exact continuousAt_const.congr (notMem_tsupport_iff_eventuallyEq.mp hx).symm

private theorem compact_mul_integrable {n : ℕ} {Ω : Set (Model n)}
    (hΩ : IsOpen Ω) {χ u : Model n → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (hu : ContinuousOn u Ω) :
    Integrable (fun x => χ x * u x) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact local_continuous_of_tsupport hΩ (hχ.continuousOn.mul hu)
      (tsupport_mul_subset_left.trans hs)
  · exact hc.mul_right


private theorem error_tsupport (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    tsupport (error n r hr k) ⊆ tsupport (localCut n r hr : Model (n + 2) → ℝ) := by
  have he : error n r hr k = fun x => localCut n r hr x *
      (Semipositive.divisorProfile (coordinate n) (fun _ => 0) ((k : ℝ) + 1) x - 1) := by
    ext x
    simp only [error, cut, Semipositive.divisorCut]
    ring
  rw [he]
  exact tsupport_mul_subset_left

/-- Smoothness and ambient compact support of the actual error; its support may meet the divisor. -/
theorem error_smooth_compact (n : ℕ) (r : ℝ) (hr : 0 < r) (k : ℕ) :
    ContDiff ℝ ∞ (error n r hr k) ∧ HasCompactSupport (error n r hr k) :=
  ⟨(cut_smooth_support n r hr k).1.sub (localCut n r hr).contDiff,
    (localCut n r hr).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
      (error_tsupport n r hr k)⟩

private theorem field_eval_continuousOn {d k : ℕ} {Ω : Set (Model d)}
    {F : Model d → RealForm d k} (hF : ContinuousOn F Ω) (b : Fin k → Model d) :
    ContinuousOn (fun x => F x b) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model d) ℝ b).continuous.comp_continuousOn hF

private theorem mixed_ddC_contDiffOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContDiffOn ℝ ∞ (mixedField (fun i => ddC (u i))) Ω :=
  contDiffOn_mixedField (fun i => contDiffOn_ddC hΩ (hu i))

private theorem density_continuousOn {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω) :
    ContinuousOn (MixedLogMass.density u) Ω := by
  have hc := field_eval_continuousOn (mixed_ddC_contDiffOn hΩ hu).continuousOn
    (realFrame (n + 1) (2 * (n + 2)) rfl)
  exact hc

private theorem density_nonneg {n : ℕ} {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} (hu : ∀ i, ContDiffOn ℝ ∞ (u i) Ω)
    (hp : ∀ i, IsPSHOn (u i) Ω) {x : Model (n + 2)} (hx : x ∈ Ω) :
    0 ≤ MixedLogMass.density u x :=
  mixed_top_nonneg (n + 1) (fun i => ddC (u i) x)
    (fun i => ⟨MixedLocalMass.ddC_comp_complexJ ((hu i).contDiffAt (hΩ.mem_nhds hx)),
      hp i x hx⟩)

private theorem rawLog_nonneg {n : ℕ} {x : Model (n + 2)} (hx : ‖x‖ ≤ 1) :
    0 ≤ CoordinateLog.rawLog n x := by
  have hz : ‖coordinate n x‖ ≤ 1 := (PiLp.norm_apply_le x 0).trans hx
  unfold CoordinateLog.rawLog
  apply neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) ?_)
  nlinarith [norm_nonneg (coordinate n x)]

private theorem ae_coordinate_ne_zero (n : ℕ) :
    ∀ᵐ x : Model (n + 2), coordinate n x ≠ 0 := by
  apply ae_iff.mpr
  simpa only [not_not] using CoordinateLog.coordinate_zero_null n

/-- The logarithmic tail bound holds off the genuine null divisor for the literal raw error. -/
theorem error_sq_tail {n : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ) {x : Model (n + 2)}
    (hx : coordinate n x ≠ 0) (hn : 0 ≤ CoordinateLog.rawLog n x) :
    error n r hr k x ^ 2 ≤ CoordinateLog.rawLog n x / ((k : ℝ) + 1) := by
  have ht : 0 < (k : ℝ) + 1 := by positivity
  by_cases hlog : CoordinateLog.rawLog n x ≤ (k : ℝ) + 1
  · rw [error, cut_eq_of_log_le n r hr k x hlog hx, sub_self, zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg hn ht.le
  · have hc := cut_bounds n r hr k x
    have hχ0 := (localCut n r hr).nonneg (x := x)
    have hχ1 := (localCut n r hr).le_one (x := x)
    have hs : error n r hr k x ^ 2 ≤ 1 := by dsimp [error]; nlinarith
    exact hs.trans ((le_div_iff₀ ht).mpr (by simpa using (not_le.mp hlog).le))

/-- Mixed mass recovery has a uniform reciprocal-index rate from the singular weighted bound. -/
theorem mass_error_bound {n : ℕ} {r R : ℝ} (hr : 0 < r) (hR : r < R)
    (hR1 : R ≤ 1 / 2) {Ω : Set (Model (n + 2))} (hΩ : IsOpen Ω)
    (hb : Metric.closedBall 0 R ⊆ Ω)
    {u : Fin (n + 2) → Model (n + 2) → ℝ} {A : Fin (n + 2) → ℝ}
    (hu : PshFamily Ω R u A) (k : ℕ) :
    Integrable (fun x => error n r hr k x ^ 2 * MixedLogMass.density u x) volume ∧
    0 ≤ (∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x) ∧
    (∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x) ≤
      MixedLogMass.bound n (MixedLogMass.middle r R) R
        (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 /
        ((k : ℝ) + 1) * ∏ i, A i := by
  let s := MixedLogMass.middle r R
  have hrs : r < s := (MixedLogMass.middle_between hR).1
  have hsR : s < R := (MixedLogMass.middle_between hR).2
  have her := error_smooth_compact n r hr k
  have hsub := (error_tsupport n r hr k).trans (localCut_subset hr hR hb)
  have hi : Integrable (fun x => error n r hr k x ^ 2 * MixedLogMass.density u x) := by
    simpa only [pow_two, Pi.mul_apply] using
      compact_mul_integrable hΩ (her.1.continuous.mul her.1.continuous)
        (her.2.mul_right (f' := error n r hr k))
        (tsupport_mul_subset_left.trans hsub) (density_continuousOn hΩ hu.1)
  obtain ⟨_, _, _, _, _, _, _, _, hwm⟩ :=
    MixedLogMass.weighted_mass n s R (hr.trans hrs) hsR hR1
  have hm := hwm Ω hΩ hb u A hu.1 hu.2.1 hu.2.2.1 hu.2.2.2
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 s) :
      error n r hr k x ^ 2 * MixedLogMass.density u x = 0 := by
    have hxe : x ∉ tsupport (error n r hr k) := by
      intro hx'
      have hxχ := error_tsupport n r hr k hx'
      rw [localCut_support] at hxχ
      exact hx (Metric.closedBall_subset_ball hrs hxχ)
    rw [image_eq_zero_of_notMem_tsupport hxe, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have hnonneg : ∀ x, 0 ≤ error n r hr k x ^ 2 * MixedLogMass.density u x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 s
    · exact mul_nonneg (sq_nonneg _) (hm.1 x hx)
    · rw [hz x hx]
  refine ⟨hi, integral_nonneg hnonneg, ?_⟩
  have hdom : (fun x => error n r hr k x ^ 2 * MixedLogMass.density u x) ≤ᵐ[
      volume.restrict (Metric.ball 0 s)]
      (fun x => (1 / ((k : ℝ) + 1)) * (CoordinateLog.rawLog n x * MixedLogMass.density u x)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_coordinate_ne_zero n)] with x hx hx0
    have hxR : ‖x‖ ≤ 1 := by
      have hxs : ‖x‖ < s := by simpa only [Metric.mem_ball, dist_zero_right] using hx
      linarith
    have he := mul_le_mul_of_nonneg_right (error_sq_tail hr k hx0 (rawLog_nonneg hxR)) (hm.1 x hx)
    convert he using 1; ring
  calc
    _ = ∫ x in Metric.ball 0 s, error n r hr k x ^ 2 * MixedLogMass.density u x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 s, (1 / ((k : ℝ) + 1)) *
        (CoordinateLog.rawLog n x * MixedLogMass.density u x) :=
      integral_mono_ae hi.integrableOn (hm.2.1.const_mul _) hdom
    _ = (1 / ((k : ℝ) + 1)) * ∫ x in Metric.ball 0 s,
        CoordinateLog.rawLog n x * MixedLogMass.density u x := integral_const_mul _ _
    _ ≤ (1 / ((k : ℝ) + 1)) *
        (MixedLogMass.bound n s R (hr.trans hrs) hsR * ∏ i, A i) :=
      mul_le_mul_of_nonneg_left hm.2.2.2.1 (by positivity)
    _ = _ := by ring

private theorem weightedPair_sum_bound {n : ℕ} {T : RealForm (n + 1) (2 * n)}
    (hT : PositiveWeight T) (p q : Model (n + 1) →L[ℝ] ℝ) :
    weightedPair T (p + q) (p + q) ≤ 2 * weightedPair T p p + 2 * weightedPair T q q := by
  have hn := weightedPair_nonneg hT (p + (-1 : ℝ) • q)
  simp only [weightedPair_add_left, weightedPair_add_right,
    weightedPair_smul_left, weightedPair_smul_right] at hn ⊢
  nlinarith

private theorem rawLog_eq (n : ℕ) :
    CoordinateLog.rawLog n = logLimit (coordinate n) (fun _ => 0) := by
  funext x
  exact CoordinateLog.rawLog_eq_logLimit n x

/-- Literal logarithmic derivative comparison at a positive scale off the divisor. -/
theorem fderiv_rawLog_regularized {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {x : Model (n + 2)} (hx : coordinate n x ≠ 0) :
    fderiv ℝ (CoordinateLog.rawLog n) x =
      ((weightedNorm (coordinate n) (fun _ => 0) x + ε) /
        weightedNorm (coordinate n) (fun _ => 0) x) •
          fderiv ℝ (MixedLogMass.ell n ε) x := by
  let s := weightedNorm (coordinate n) (fun _ => 0)
  have hs : 0 < s x := (weightedNorm_nonneg _ _ _).lt_of_ne'
    (mt (weightedNorm_eq_zero _ _ x).mp hx)
  have hd := (((contDiffOn_weightedNorm (coordinate n).contDiff.contDiffOn
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model (n + 2) => (0 : ℝ)) univ)).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by simp)).hasFDerivAt
  change HasFDerivAt s (fderiv ℝ s x) x at hd
  have hraw : fderiv ℝ (CoordinateLog.rawLog n) x = -(s x)⁻¹ • fderiv ℝ s x := by
    rw [rawLog_eq]
    change fderiv ℝ (fun y => -Real.log (s y)) x = _
    convert ((hd.log hs.ne').neg).fderiv using 1
    rw [neg_smul]
  have hreg : fderiv ℝ (MixedLogMass.ell n ε) x =
      -(s x + ε)⁻¹ • fderiv ℝ s x := by
    change fderiv ℝ (fun y => -Real.log (s y + ε)) x = _
    convert (((hd.add_const ε).log (add_pos hs hε).ne').neg).fderiv using 1
    rw [neg_smul]
  rw [hraw, hreg, smul_smul]
  congr 1
  change -(s x)⁻¹ = ((s x + ε) / s x) * -(s x + ε)⁻¹
  field_simp [hs.ne', (add_pos hs hε).ne']

/-- The actual error differential, with the same accepted cutoff profile. -/
theorem fderiv_error {n : ℕ} {r : ℝ} (hr : 0 < r) (k : ℕ)
    {x : Model (n + 2)} (hx : coordinate n x ≠ 0) :
    fderiv ℝ (error n r hr k) x =
      (Analysis.CutoffProfile.value (CoordinateLog.rawLog n x / ((k : ℝ) + 1)) - 1) •
        fderiv ℝ (localCut n r hr : Model (n + 2) → ℝ) x +
      (localCut n r hr x * deriv Analysis.CutoffProfile.value
        (CoordinateLog.rawLog n x / ((k : ℝ) + 1)) / ((k : ℝ) + 1)) •
        fderiv ℝ (CoordinateLog.rawLog n) x := by
  let R : ℝ := (k : ℝ) + 1
  let χ := localCut n r hr
  have hne := (coordinate n).continuous.continuousAt.eventually_ne hx
  have hs : weightedNorm (coordinate n) (fun _ => 0) x ≠ 0 :=
    mt (weightedNorm_eq_zero _ _ x).mp hx
  have hℓ : DifferentiableAt ℝ (CoordinateLog.rawLog n) x := by
    rw [rawLog_eq]
    exact (((contDiffOn_weightedNorm (coordinate n).contDiff.contDiffOn
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Model (n + 2) => (0 : ℝ)) univ)).contDiffAt
        (isOpen_univ.mem_nhds (mem_univ x))).differentiableAt (by simp)).log hs |>.neg
  have hdiv : HasFDerivAt (fun y => CoordinateLog.rawLog n y / R)
      ((1 / R) • fderiv ℝ (CoordinateLog.rawLog n) x) x := by
    convert hℓ.hasFDerivAt.const_smul (1 / R) using 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, one_mul, mul_comm]
  have hp := (Analysis.CutoffProfile.contDiff.differentiable (by simp)
    (CoordinateLog.rawLog n x / R)).hasDerivAt.comp_hasFDerivAt x hdiv
  have hχ : ContDiff ℝ ∞ (χ : Model (n + 2) → ℝ) := χ.contDiff
  have hχd := (hχ.differentiable (by simp) x).hasFDerivAt
  have hprod := (hχd.mul hp).sub hχd
  have he : error n r hr k =ᶠ[𝓝 x]
      (fun y => χ y * Analysis.CutoffProfile.value (CoordinateLog.rawLog n y / R) - χ y) := by
    filter_upwards [hne] with y hy
    simp only [error, cut, Semipositive.divisorCut, Semipositive.divisorProfile,
      ite_eq_right hy, ← rawLog_eq, R, χ]
  rw [he.fderiv_eq]
  have hderiv := hprod.fderiv
  change fderiv ℝ (fun y => χ y * Analysis.CutoffProfile.value
    (CoordinateLog.rawLog n y / R) - χ y) x = _ at hderiv
  rw [hderiv]
  ext v
  simp only [_root_.add_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul,
    Function.comp_apply, R, χ]
  ring

private theorem profile_error_sq {t ℓ : ℝ} (ht : 0 < t) (hℓ : 0 ≤ ℓ) :
    (Analysis.CutoffProfile.value (ℓ / t) - 1) ^ 2 ≤ ℓ / t := by
  by_cases hh : ℓ ≤ t
  · rw [Analysis.CutoffProfile.one_of_le_one ((div_le_iff₀ ht).mpr (by simpa using hh))]
    simpa using div_nonneg hℓ ht.le
  · have hm := Analysis.CutoffProfile.mem_Icc (ℓ / t)
    have hb : (Analysis.CutoffProfile.value (ℓ / t) - 1) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hm.1 (sub_nonneg.mpr hm.2)]
    exact hb.trans ((le_div_iff₀ ht).mpr (by simpa using (not_le.mp hh).le))

/-- Only the actual transition band is used to compare raw and regularized energy. -/
theorem profile_deriv_energy {n : ℕ} {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))}
    {x : Model (n + 2)} (hT : PositiveWeight (T x)) (hx : coordinate n x ≠ 0) (k : ℕ) :
    deriv Analysis.CutoffProfile.value (CoordinateLog.rawLog n x / ((k : ℝ) + 1)) ^ 2 *
        weightedEnergy T (CoordinateLog.rawLog n) x ≤
      4 * Analysis.CutoffProfile.derivBound ^ 2 *
        weightedEnergy T (MixedLogMass.ell n (epsilon k)) x := by
  let t : ℝ := (k : ℝ) + 1
  let s := weightedNorm (coordinate n) (fun _ => 0) x
  let q := (s + epsilon k) / s
  let D := deriv Analysis.CutoffProfile.value (CoordinateLog.rawLog n x / t)
  have ht : 0 < t := by dsimp [t]; positivity
  have hs : 0 < s := (weightedNorm_nonneg _ _ _).lt_of_ne'
    (mt (weightedNorm_eq_zero _ _ x).mp hx)
  have hE : 0 ≤ weightedEnergy T (MixedLogMass.ell n (epsilon k)) x :=
    weightedPair_nonneg hT _
  by_cases hD : D = 0
  · change D ^ 2 * _ ≤ _
    rw [hD, zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hl : CoordinateLog.rawLog n x / t < 2 := by
    by_contra h
    exact hD (Analysis.CutoffProfile.deriv_zero_of_ge (not_lt.mp h))
  have hlog : Real.log s = -CoordinateLog.rawLog n x := by
    rw [rawLog_eq]
    simp only [logLimit, neg_neg, s]
  have hεs : epsilon k ≤ s := by
    calc
      epsilon k = Real.exp (-4 * t) := rfl
      _ ≤ Real.exp (Real.log s) := by
        apply Real.exp_le_exp.mpr
        rw [hlog]
        have hlt := (div_lt_iff₀ ht).mp hl
        linarith
      _ = s := Real.exp_log hs
  have hq0 : 0 ≤ q := div_nonneg (add_pos hs (epsilon_mem_Ioc k).1).le hs.le
  have hq2 : q ≤ 2 := (div_le_iff₀ hs).mpr (by linarith)
  have hq : q ^ 2 ≤ 4 := by nlinarith
  have hDb : D ^ 2 ≤ Analysis.CutoffProfile.derivBound ^ 2 := by
    apply sq_le_sq.mpr
    simpa only [abs_of_nonneg Analysis.CutoffProfile.derivBound_nonneg] using
      Analysis.CutoffProfile.abs_deriv_le_derivBound (CoordinateLog.rawLog n x / t)
  have heq : weightedEnergy T (CoordinateLog.rawLog n) x =
      q ^ 2 * weightedEnergy T (MixedLogMass.ell n (epsilon k)) x := by
    unfold weightedEnergy
    rw [fderiv_rawLog_regularized (epsilon_mem_Ioc k).1 hx,
      weightedPair_smul_left, weightedPair_smul_right]
    dsimp only [q, s]
    ring
  change D ^ 2 * _ ≤ _
  rw [heq]
  have hmul := mul_le_mul hDb hq (sq_nonneg q) (sq_nonneg Analysis.CutoffProfile.derivBound)
  have := mul_le_mul_of_nonneg_right hmul hE
  nlinarith only [this]

/-- Sharp index scaling comes from the profile derivative and the logarithmic tail separately. -/
theorem error_energy_pointwise {n : ℕ} {r : ℝ} (hr : 0 < r)
    {T : Model (n + 2) → RealForm (n + 2) (2 * (n + 1))}
    {x : Model (n + 2)} (hT : PositiveWeight (T x)) (hx : coordinate n x ≠ 0)
    (hn : 0 ≤ CoordinateLog.rawLog n x) (k : ℕ) :
    weightedEnergy T (error n r hr k) x ≤
      (2 / ((k : ℝ) + 1)) * (CoordinateLog.rawLog n x *
        weightedEnergy T (localCut n r hr) x) +
      (8 * Analysis.CutoffProfile.derivBound ^ 2 / ((k : ℝ) + 1) ^ 2) *
        (localCut n r hr x ^ 2 * weightedEnergy T (MixedLogMass.ell n (epsilon k)) x) := by
  let t : ℝ := (k : ℝ) + 1
  let χ := localCut n r hr
  let a := Analysis.CutoffProfile.value (CoordinateLog.rawLog n x / t) - 1
  let b := χ x * deriv Analysis.CutoffProfile.value (CoordinateLog.rawLog n x / t) / t
  have ht : 0 < t := by dsimp [t]; positivity
  have hEχ : 0 ≤ weightedEnergy T χ x := weightedPair_nonneg hT _
  have h1 := mul_le_mul_of_nonneg_right (profile_error_sq ht hn) hEχ
  have h2 := mul_le_mul_of_nonneg_left (profile_deriv_energy hT hx k)
    (div_nonneg (sq_nonneg (χ x)) (sq_nonneg t))
  have hsum := weightedPair_sum_bound hT (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x)
    (b • fderiv ℝ (CoordinateLog.rawLog n) x)
  change weightedPair (T x) _ _ ≤ _
  rw [fderiv_error hr k hx]
  change weightedPair (T x) (a • fderiv ℝ (χ : Model (n + 2) → ℝ) x +
    b • fderiv ℝ (CoordinateLog.rawLog n) x) _ ≤ _
  simp only [weightedPair_smul_left, weightedPair_smul_right] at hsum
  have hb : b ^ 2 * weightedEnergy T (CoordinateLog.rawLog n) x ≤
      (4 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) *
        (χ x ^ 2 * weightedEnergy T (MixedLogMass.ell n (epsilon k)) x) := by
    convert h2 using 1 <;> dsimp only [b, t, χ] <;>
      field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
  have ha : a ^ 2 * weightedEnergy T χ x ≤
      (CoordinateLog.rawLog n x / t) * weightedEnergy T χ x := h1
  dsimp only [weightedEnergy] at ha hb
  calc
    _ ≤ 2 * (a ^ 2 * weightedPair (T x) (fderiv ℝ (χ : Model (n + 2) → ℝ) x)
          (fderiv ℝ (χ : Model (n + 2) → ℝ) x)) +
        2 * (b ^ 2 * weightedPair (T x) (fderiv ℝ (CoordinateLog.rawLog n) x)
          (fderiv ℝ (CoordinateLog.rawLog n) x)) := by nlinarith only [hsum]
    _ ≤ 2 * ((CoordinateLog.rawLog n x / t) * weightedPair (T x)
          (fderiv ℝ (χ : Model (n + 2) → ℝ) x) (fderiv ℝ (χ : Model (n + 2) → ℝ) x)) +
        2 * ((4 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) * (χ x ^ 2 *
          weightedPair (T x) (fderiv ℝ (MixedLogMass.ell n (epsilon k)) x)
            (fderiv ℝ (MixedLogMass.ell n (epsilon k)) x))) := by linarith
    _ = _ := by dsimp only [t, χ, weightedEnergy]; ring

private theorem contDiffOn_wedge {n k l : ℕ} {Ω : Set (Model n)}
    {a : Model n → RealForm n k} {b : Model n → RealForm n l}
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω) :
    ContDiffOn ℝ ∞ (fun x => a x ∧[ℝ] b x) Ω :=
  (isBoundedBilinearMap_wedgeProduct (ContinuousLinearMap.mul ℝ ℝ)).contDiff
    |>.comp₂_contDiffOn ha hb

private theorem contDiffOn_weightedTrace {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {α : Model (n + 1) → RealForm (n + 1) 2}
    (hT : ContDiffOn ℝ ∞ T Ω) (hα : ContDiffOn ℝ ∞ α Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedTrace (T x) (α x)) Ω :=
  (ContinuousAlternatingMap.apply ℝ (Model (n + 1)) ℝ
    (realFrame n _ (by omega))).contDiff.comp_contDiffOn (contDiffOn_wedge hα hT)

private theorem contDiffOn_weightedPair {n : ℕ} {Ω : Set (Model (n + 1))}
    {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    {p q : Model (n + 1) → (Model (n + 1) →L[ℝ] ℝ)}
    (hT : ContDiffOn ℝ ∞ T Ω) (hp : ContDiffOn ℝ ∞ p Ω)
    (hq : ContDiffOn ℝ ∞ q Ω) :
    ContDiffOn ℝ ∞ (fun x => weightedPair (T x) (p x) (q x)) Ω := by
  apply contDiffOn_const.mul
  apply contDiffOn_weightedTrace hT
  apply contDiffOn_wedge
  · exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model (n + 1)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearMap.contDiff.comp_contDiffOn hp
  · exact (dCMap (n + 1)).contDiff.comp_contDiffOn hq

private theorem weightedEnergy_tsupport_subset {n : ℕ}
    (T : Model (n + 1) → RealForm (n + 1) (2 * n)) (u : Model (n + 1) → ℝ) :
    tsupport (weightedEnergy T u) ⊆ tsupport u := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd := fderiv_of_notMem_tsupport ℝ hn
  exact hx (by simp [weightedEnergy, hd])

private theorem compact_weighted_energy_integrable {n : ℕ} {Ω : Set (Model (n + 1))}
    (hΩ : IsOpen Ω) {T : Model (n + 1) → RealForm (n + 1) (2 * n)}
    (hT : ContDiffOn ℝ ∞ T Ω) {u : Model (n + 1) → ℝ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (hs : tsupport u ⊆ Ω) :
    Integrable (weightedEnergy T u) := by
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ u) Ω :=
    (hu.fderiv_right (m := ∞) (by simp)).contDiffOn
  have hcont : ContinuousOn (weightedEnergy T u) Ω :=
    (contDiffOn_weightedPair hT hd hd).continuousOn
  have hsub := weightedEnergy_tsupport_subset T u
  exact (local_continuous_of_tsupport hΩ hcont (hsub.trans hs)).integrable_of_hasCompactSupport
    (hc.of_isClosed_subset (isClosed_tsupport _) hsub)

/-- A geometry-only constant controls the differential error for every distinct psh family. -/
theorem energy_recovery (n : ℕ) (r R : ℝ) (hr : 0 < r) (hR : r < R) (hR1 : R ≤ 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Set (Model (n + 2))), IsOpen Ω → Metric.closedBall 0 R ⊆ Ω →
      ∀ (v : Fin (n + 1) → Model (n + 2) → ℝ) (A : Fin (n + 1) → ℝ),
      PshFamily Ω R v A → ∀ k,
      Integrable (weightedEnergy (energyWeight v) (error n r hr k)) volume ∧
      0 ≤ (∫ x, weightedEnergy (energyWeight v) (error n r hr k) x) ∧
      (∫ x, weightedEnergy (energyWeight v) (error n r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i := by
  let χ := localCut n r hr
  obtain ⟨D, hD, hDb⟩ := compact_energy_bound
    (χ.contDiff : ContDiff ℝ ∞ (χ : Model (n + 2) → ℝ)) χ.hasCompactSupport
  obtain ⟨S, hS, hSb⟩ := log_spike n r R hr hR hR1
  let s := MixedLogMass.middle r R
  have hrs : r < s := (MixedLogMass.middle_between hR).1
  have hsR : s < R := (MixedLogMass.middle_between hR).2
  let B := MixedLogMass.bound n s R (hr.trans hrs) hsR
  have hB : 0 < B := MixedLogMass.bound_pos n (hr.trans hrs) hsR hR1
  let C := 2 * D * B + 8 * Analysis.CutoffProfile.derivBound ^ 2 * S
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Ω hΩ hb v A hv k
  let T := energyWeight v
  let q : Model (n + 2) → ℝ := fun x => ‖x‖ ^ 2
  let w : Fin (n + 2) → Model (n + 2) → ℝ := Fin.cons q v
  let A' : Fin (n + 2) → ℝ := Fin.cons 1 A
  let t : ℝ := (k : ℝ) + 1
  have ht : 0 < t := by dsimp [t]; positivity
  have hws : ∀ i, ContDiffOn ℝ ∞ (w i) Ω :=
    Fin.cases (contDiff_id.norm_sq ℝ).contDiffOn (fun i => hv.1 i)
  have hwp : ∀ i, IsPSHOn (w i) Ω :=
    Fin.cases (fun x _ => quadratic_psh (n + 2) x (mem_univ x)) (fun i => hv.2.1 i)
  have hA' : ∀ i, 0 ≤ A' i := Fin.cases (by change (0 : ℝ) ≤ 1; norm_num)
    (fun i => hv.2.2.1 i)
  have hwB : ∀ i x, x ∈ Metric.closedBall 0 R → |w i x| ≤ A' i := by
    refine Fin.cases ?_ (fun i => hv.2.2.2 i)
    intro x hx
    have hxR : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    change |‖x‖ ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg x]
  obtain ⟨_, _, _, _, _, _, _, _, hwm⟩ :=
    MixedLogMass.weighted_mass n s R (hr.trans hrs) hsR hR1
  have hm := hwm Ω hΩ hb w A' hws hwp hA' hwB
  have hsG := (hSb Ω hΩ hb v A hv).2.2 k
  let F := weightedEnergy T (error n r hr k)
  let G := fun x => χ x ^ 2 * weightedEnergy T (MixedLogMass.ell n (epsilon k)) x
  have hiG : Integrable G := hsG.2.2.2.1
  have hGb : (∫ x, G x) ≤ S * t * ∏ i, A i := hsG.2.2.2.2.2.2.2
  have her := error_smooth_compact n r hr k
  have hi : Integrable F := compact_weighted_energy_integrable hΩ
    (energyWeight_contDiffOn hΩ hv.1) her.1 her.2
    ((error_tsupport n r hr k).trans (localCut_subset hr hR hb))
  have hz (x : Model (n + 2)) (hx : x ∉ Metric.ball 0 s) : F x = 0 := by
    have hxe : x ∉ tsupport (error n r hr k) := by
      intro h
      have hχ := error_tsupport n r hr k h
      rw [localCut_support] at hχ
      exact hx (Metric.closedBall_subset_ball hrs hχ)
    simp only [F, weightedEnergy, fderiv_of_notMem_tsupport ℝ hxe, weightedPair_zero_left]
  have hF0 : ∀ x, 0 ≤ F x := by
    intro x
    by_cases hx : x ∈ Metric.ball 0 s
    · exact weightedPair_nonneg (energyWeight_positive hΩ hv.1 hv.2.1
        (hb (Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx)))) _
    · rw [hz x hx]
  have hG0 : ∀ x, 0 ≤ G x := by
    intro x
    by_cases hx : x ∈ tsupport (χ : Model (n + 2) → ℝ)
    · exact mul_nonneg (sq_nonneg _) (weightedPair_nonneg
        (energyWeight_positive hΩ hv.1 hv.2.1 ((localCut_subset hr hR hb) hx)) _)
    · simp only [G, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0), zero_mul]
      exact le_rfl
  have hGball : (∫ x in Metric.ball 0 s, G x) ≤ ∫ x, G x :=
    setIntegral_le_integral hiG (Eventually.of_forall hG0)
  have hdom : F ≤ᵐ[volume.restrict (Metric.ball 0 s)]
      (fun x => (2 * D / t) * (CoordinateLog.rawLog n x * MixedLogMass.density w x) +
        (8 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) * G x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_coordinate_ne_zero n)] with x hx hx0
    have hxR : x ∈ Metric.closedBall 0 R :=
      Metric.ball_subset_closedBall ((Metric.ball_subset_ball hsR.le) hx)
    have hp := energyWeight_positive hΩ hv.1 hv.2.1 (hb hxR)
    have hnorm : ‖x‖ ≤ 1 := by
      have : ‖x‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hxR
      linarith
    have hn := rawLog_nonneg hnorm
    have htr : 0 ≤ weightedTrace (T x) (omega (n + 2)) :=
      hp.2 _ (omega_comp_complexJ _) (fun z => by rw [omega_diagonal]; positivity)
    have hd : MixedLogMass.density w x = 2 * weightedTrace (T x) (omega (n + 2)) := by
      rw [show w = Fin.cons q v from rfl, density_cons_eq_trace, quadratic_ddC, weightedTrace_smul]
    have hEb : weightedEnergy T χ x ≤ D * MixedLogMass.density w x := by
      have := hDb (T x) hp x
      change weightedEnergy T χ x ≤ D * weightedTrace (T x) (omega (n + 2)) at this
      rw [hd]
      nlinarith
    have he := error_energy_pointwise hr hp hx0 hn k
    have hmul := mul_le_mul_of_nonneg_left hEb
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht.le) hn)
    change F x ≤ _ at he
    calc
      F x ≤ (2 / t) * (CoordinateLog.rawLog n x * weightedEnergy T χ x) +
          (8 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) * G x := he
      _ ≤ _ := by
        apply add_le_add _ le_rfl
        convert hmul using 1 <;> ring
  have hmassB : (∫ x in Metric.ball 0 s, CoordinateLog.rawLog n x * MixedLogMass.density w x) ≤
      B * ∏ i, A i := by
    simpa only [A', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul] using hm.2.2.2.1
  refine ⟨hi, integral_nonneg hF0, ?_⟩
  calc
    (∫ x, F x) = ∫ x in Metric.ball 0 s, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ ≤ ∫ x in Metric.ball 0 s, (2 * D / t) *
        (CoordinateLog.rawLog n x * MixedLogMass.density w x) +
        (8 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) * G x :=
      integral_mono_ae hi.integrableOn
        ((hm.2.1.const_mul _).add (hiG.integrableOn.const_mul _)) hdom
    _ = (2 * D / t) * (∫ x in Metric.ball 0 s,
        CoordinateLog.rawLog n x * MixedLogMass.density w x) +
        (8 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) * ∫ x in Metric.ball 0 s, G x := by
      rw [integral_add (hm.2.1.const_mul _) (hiG.integrableOn.const_mul _),
        integral_const_mul, integral_const_mul]
    _ ≤ (2 * D / t) * (B * ∏ i, A i) +
        (8 * Analysis.CutoffProfile.derivBound ^ 2 / t ^ 2) * (S * t * ∏ i, A i) :=
      add_le_add (mul_le_mul_of_nonneg_left hmassB (by positivity))
        (mul_le_mul_of_nonneg_left (hGball.trans hGb) (by positivity))
    _ = _ := by change _ = C / t * ∏ i, A i; dsimp only [C]; field_simp

private theorem reciprocal_rate_tendsto {f : ℕ → ℝ} {C A : ℝ}
    (h0 : ∀ k, 0 ≤ f k) (hb : ∀ k, f k ≤ C / ((k : ℝ) + 1) * A) :
    Tendsto f atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℕ => C / ((k : ℝ) + 1) * A) atTop (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C).mul_const A
    simpa only [mul_zero, zero_mul, mul_one_div] using h
  exact squeeze_zero h0 hb ht

/-- The full mixed capacity contract with constants selected before every potential family. -/
theorem capacity : CapacityContract := by
  intro n r R hr hR hR1
  obtain ⟨E, hE, hEb⟩ := energy_recovery n r R hr hR hR1
  let B := MixedLogMass.bound n (MixedLogMass.middle r R) R
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2
  have hB : 0 < B := MixedLogMass.bound_pos n
    (hr.trans (MixedLogMass.middle_between hR).1) (MixedLogMass.middle_between hR).2 hR1
  let C := B + E
  have hBC : B ≤ C := by dsimp [C]; linarith
  have hEC : E ≤ C := by dsimp [C]; linarith
  refine ⟨C, by dsimp [C]; positivity, cut_smooth_support n r hr,
    cut_bounds n r hr, (fun _ hx => cut_eventually_eq n r hr hx), cut_eq_of_log_le n r hr,
    cut_eq_zero_of_log_ge n r hr, ?_⟩
  intro Ω hΩ hb
  constructor
  · intro u A hu
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hu.2.2.1 i)
    have he (k : ℕ) := mass_error_bound hr hR hR1 hΩ hb hu k
    have hb' (k : ℕ) : (∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hBC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩
  · intro v A hv
    have hA : 0 ≤ ∏ i, A i := Finset.prod_nonneg (fun i _ => hv.2.2.1 i)
    have he := hEb Ω hΩ hb v A hv
    have hb' (k : ℕ) : (∫ x, weightedEnergy (energyWeight v) (error n r hr k) x) ≤
        C / ((k : ℝ) + 1) * ∏ i, A i :=
      (he k).2.2.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hEC (by positivity)) hA)
    exact ⟨fun k => ⟨(he k).1, (he k).2.1, hb' k⟩,
      reciprocal_rate_tendsto (fun k => (he k).2.1) hb'⟩

private theorem mixedWedge_const {d : ℕ} (α : RealForm d 2) (k : ℕ) :
    mixedWedge k (fun _ => α) = Kahler.wedgePower α k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [mixedWedge, Kahler.wedgePower, ih]

private theorem regular_integral_eq {n : ℕ} {Ω : TopologicalSpace.Opens (Model (n + 2))}
    {F : Model (n + 2) → ℝ} (hF : ∀ x, x ∉ Ω → F x = 0) :
    (∫ x in (regular n Ω : Set (Model (n + 2))), F x) = ∫ x, F x := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [ae_coordinate_ne_zero n] with x hx hxU
  exact hF x (fun hxΩ => hxU ⟨hxΩ, hx⟩)

/-- The SAME cutoff/error has actual physical mass and gradient rates with no volume assumption. -/
theorem physical : PhysicalContract := by
  intro n r R hr hR hR1
  obtain ⟨C, hC, _, _, _, _, _, hCb⟩ := capacity n r R hr hR hR1
  refine ⟨C, hC, ?_⟩
  intro Ω hb v A hv hp hA hbA g hg hw
  let U := regular n Ω
  let u : Fin (n + 2) → Model (n + 2) → ℝ := fun _ => v
  let w : Fin (n + 1) → Model (n + 2) → ℝ := fun _ => v
  have hfamily (m : ℕ) : PshFamily (Ω : Set (Model (n + 2))) R
      (fun _ : Fin m => v) (fun _ => A) :=
    ⟨fun _ => hv, fun _ => hp, fun _ => hA, fun _ => hbA⟩
  have hm := ((hCb Ω Ω.isOpen hb).1 u (fun _ => A) (hfamily (n + 2))).1
  have he := ((hCb Ω Ω.isOpen hb).2 w (fun _ => A) (hfamily (n + 1))).1
  have hfM : (1 : ℝ) ≤ (n + 2).factorial := by exact_mod_cast Nat.factorial_pos (n + 2)
  have hfE : (1 : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_pos (n + 1)
  have hfM0 : ((n + 2).factorial : ℝ) ≠ 0 := by positivity
  have hfE0 : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  have hwM (x : U) : MixedLogMass.density u x =
      ((n + 2).factorial : ℝ) * Kahler.density g x := by
    change topCoeff (n := n + 1) rfl (mixedWedge (n + 2) (fun _ => ddC v x)) = _
    rw [mixedWedge_const, ← hw x x.property]
    exact topCoeff_wedgePower hg x.property
  have hwE (x : U) : energyWeight w x = Kahler.weight g x := by
    change mixedWedge (n + 1) (fun _ => ddC v x) = _
    rw [mixedWedge_const, ← hw x x.property]
    rfl
  have hmass (k : ℕ) : Integrable (fun x : U => error n r hr k x ^ 2) (physicalMeasure g) ∧
      (∫ x : U, error n r hr k x ^ 2 ∂physicalMeasure g) =
        (1 / ((n + 2).factorial : ℝ)) *
          ∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x := by
    have ht := Semipositive.physical_integral_of_weighted hg
      (fun x => error n r hr k x ^ 2 * MixedLogMass.density u x)
      (fun x : U => error n r hr k x ^ 2) ((n + 2).factorial : ℝ) hfM0
      (fun x => by rw [hwM x]; ring) (hm k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply regular_integral_eq
    intro x hx
    have hn : x ∉ tsupport (error n r hr k) :=
      fun h => hx ((error_tsupport n r hr k).trans (localCut_subset hr hR hb) h)
    rw [image_eq_zero_of_notMem_tsupport hn, zero_pow (by decide : 2 ≠ 0), zero_mul]
  have henergy (k : ℕ) :
      Integrable (fun x : U => physicalEnergy g (error n r hr k) x) (physicalMeasure g) ∧
      (∫ x : U, physicalEnergy g (error n r hr k) x ∂physicalMeasure g) =
        (1 / ((n + 1).factorial : ℝ)) *
          ∫ x, weightedEnergy (energyWeight w) (error n r hr k) x := by
    have heq (x : U) : weightedEnergy (energyWeight w) (error n r hr k) x =
        ((n + 1).factorial : ℝ) * Kahler.density g x * physicalEnergy g (error n r hr k) x := by
      change weightedPair (energyWeight w x) _ _ = _
      rw [hwE x]
      exact weightedEnergy_eq_physicalEnergy hg x
        ((error_smooth_compact n r hr k).1.differentiable (by simp) x)
    have ht := Semipositive.physical_integral_of_weighted hg
      (weightedEnergy (energyWeight w) (error n r hr k))
      (fun x : U => physicalEnergy g (error n r hr k) x) ((n + 1).factorial : ℝ) hfE0
      heq (he k).1.integrableOn
    refine ⟨ht.1, ht.2.trans ?_⟩
    congr 1
    apply regular_integral_eq
    intro x hx
    have hn : x ∉ tsupport (error n r hr k) :=
      fun h => hx ((error_tsupport n r hr k).trans (localCut_subset hr hR hb) h)
    simp only [weightedEnergy, fderiv_of_notMem_tsupport ℝ hn, weightedPair_zero_left]
  have hbm (k : ℕ) : (∫ x : U, error n r hr k x ^ 2 ∂physicalMeasure g) ≤
      C / ((k : ℝ) + 1) * A ^ (n + 2) := by
    rw [(hmass k).2]
    calc
      _ ≤ ∫ x, error n r hr k x ^ 2 * MixedLogMass.density u x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (hm k).2.1 hfM
      _ ≤ _ := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (hm k).2.2
  have hbe (k : ℕ) : (∫ x : U, physicalEnergy g (error n r hr k) x ∂physicalMeasure g) ≤
      C / ((k : ℝ) + 1) * A ^ (n + 1) := by
    rw [(henergy k).2]
    calc
      _ ≤ ∫ x, weightedEnergy (energyWeight w) (error n r hr k) x := by
        rw [one_div_mul_eq_div]
        exact div_le_self (he k).2.1 hfE
      _ ≤ _ := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using (he k).2.2
  refine ⟨?_, reciprocal_rate_tendsto (fun _ => integral_nonneg (fun _ => sq_nonneg _)) hbm,
    reciprocal_rate_tendsto (fun k => integral_nonneg (fun x => physicalEnergy_nonneg g _ x)) hbe⟩
  intro k
  refine ⟨(hmass k).1, (henergy k).1, ?_, ?_⟩
  · convert hbm k using 1; ring
  · convert hbe k using 1; ring

/-- The complete approved local smooth-coordinate log-spike, capacity and physical family. -/
theorem full_contract : FullContract := ⟨log_spike, capacity, physical⟩

end DifferentialGeometry.ComplexDifferential.MixedLogCapacity
