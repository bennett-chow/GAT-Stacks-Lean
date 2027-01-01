/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import FactorRestriction

/-! # Construct component charts from local factorizations and rank drop -/

noncomputable section

open Set Filter MeasureTheory ComplexManifold DifferentialGeometry
open ComplexManifold.PotentialCurrent
open DifferentialGeometry.DifferentialForm (exteriorDerivative wedge)
open DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.MixedTrace
open DifferentialGeometry.Integral.Measure
open scoped ContDiff Manifold Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]
    [T2Space G] [CompactSpace G]

private local instance : MeasurableSpace G := borel G
private local instance : BorelSpace G := ⟨rfl⟩
local notation "I" => 𝓘(ℝ, E)
local notation "vol" => riemannianVolumeMeasure I G

open ComplexManifold.PotentialCurrent.PositivityStokes
open DifferentialGeometry.DifferentialForm (add_wedge wedge_comm differentialWedge pullback)
open DifferentialGeometry.PDE.RicciFlow
open Manifold
open FCapacityReferenceVolumeRicciProof
local notation "Sc" => C^∞⟮I, G; ℝ⟯

open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog

omit [FiniteDimensional ℂ E] [CompactSpace G] [T2Space G] in
private lemma single_factor {ι : Type*} {d : ℕ} {A : Form E G 2} {t : ι → Sc} {p : G}
    (data : nativeDiscFactorData (fun x i => t i x) A d p) (i : ι) :
    nativeDiscFactorData (fun x (_ : Unit) => t i x) A d p := by
  classical
  obtain ⟨c, a, ha, hp, ho, sub, forw, back, s, j, u, _, sm, pos, act, off, rk⟩ := data
  let b : Finset Unit := Finset.univ.filter fun _ => i ∈ s
  have mem (k : Unit) : k ∈ b ↔ i ∈ s := by
    simp only [b, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨c, a, ha, hp, ho, sub, forw, back, b, fun _ => j i, fun _ => u i,
    fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ => sm i, fun _ => pos i,
    fun k hk => act i ((mem k).mp hk), fun k hk => off i (mt (mem k).mpr hk),
    fun k hk => rk i ((mem k).mp hk)⟩

/-- Only off the axes do we change the target to the open where this
particular section is positive. The field used to test rank stays on
the whole chart. -/
theorem factor_charts {ι : Type*} (d : ℕ) (h : SmoothRiemannianMetric I G)
    (A : Form E G 2) (t : ι → Sc) : FactorCharts d h A t := by
  classical
  intro dim kh sem data i
  let Ω : TopologicalSpace.Opens G :=
    ⟨{p | 0 < t i p}, isOpen_lt continuous_const (t i).contMDiff.continuous⟩
  have ae : ∀ᵐ x ∂vol h, x ∈ Ω := factor_positive h dim data i
  refine ⟨Ω, ae, fun x => x.property, ?_⟩
  intro L hl p
  let : Nonempty G := ⟨p⟩
  let : (vol h).IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  obtain ⟨y, hy⟩ := ae.exists
  let r := fun x (_ : Unit) => t i x
  have mem (z : G) : z ∈ Ω ↔ 0 < ∏ k, r z k := by
    change 0 < t i z ↔ _
    simp [r]
  obtain ⟨O, op, center, a, ha, ψ, s, q, hψ, jets, hq, pos, rk, good, cover⟩ :=
    native_disc_factor_chart Ω r mem A d p (single_factor (data p) i)
  let U : TopologicalSpace.Opens (Model (d + 2)) :=
    ⟨Metric.ball 0 (2 * a), Metric.isOpen_ball⟩
  obtain ⟨semi, g, herm, metric⟩ :=
    native_disc_chart_tensors h kh A sem (d + 1) U ψ hψ jets
  let f : Model (d + 2) → Ω := fun z => if hz : ψ z ∈ Ω then ⟨ψ z, hz⟩ else ⟨y, hy⟩
  have lifted (z) (hz : ψ z ∈ Ω) : (f z).val = ψ z := by simp [f, hz]
  refine ⟨O, op, center, a, ha, g, nativeDiscChartField A ψ, s, q, f, herm, semi,
    hq, pos, rk, ?_, ?_⟩
  · intro x hx hs
    obtain ⟨reg, prod⟩ := good x hx hs
    have he : (Subtype.val : Ω → G) ∘ f =ᶠ[𝓝 x] ψ := by
      have cp := (jets x hx).1.continuousAt
      filter_upwards [cp.eventually (Ω.isOpen.mem_nhds reg)] with z hz
      exact lifted z hz
    obtain ⟨diff, inner, twist⟩ := factor_restriction Ω h A ψ f x he (jets x hx).1
    refine ⟨diff, fun v w => (metric x hx v w).trans (inner v w), twist, ?_⟩
    rw [hl, lifted x reg, ← prod]
    simp [r]
  · intro z hz
    obtain ⟨x, hx, hs, he⟩ := cover z hz
    exact ⟨x, hx, hs, Subtype.ext ((lifted x (he.symm ▸ z.property)).trans he)⟩

end MMPCheck.Projective
end
