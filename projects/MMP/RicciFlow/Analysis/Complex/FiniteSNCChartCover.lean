/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow
-/
import RicciFlow.Analysis.Complex.GlobalSNCSectionCapacity

/-!
# Finite normalized SNC charts

Actual pointwise holomorphic normal forms are rescaled by complex-linear maps.
Compactness then selects finitely many normalized charts on the original manifold.
-/
noncomputable section
open Set Bundle
open scoped Bundle Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.GlobalHermitianSectionCapacity
open DifferentialGeometry.ComplexDifferential.GlobalSNCSectionCapacity
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
namespace DifferentialGeometry.ComplexDifferential.FiniteSNCChartCover
universe u v
private def scaleLinear (n : ℕ) (c : ℂ) (hc : c ≠ 0) :
    Model (n + 2) ≃L[ℂ] Model (n + 2) :=
  ContinuousLinearEquiv.smulLeft (R₁ := ℂ) (M₁ := Model (n + 2)) (Units.mk0 c hc)

private def scaleChart (n : ℕ) (c : ℂ) (hc : c ≠ 0) :
    PartialDiffeomorph 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, Model (n + 2))
      (Model (n + 2)) (Model (n + 2)) ∞ :=
  (scaleLinear n c hc).toDiffeomorph.toPartialDiffeomorph

private theorem scaleChart_apply (n : ℕ) (c : ℂ) (hc : c ≠ 0)
    (x : Model (n + 2)) : scaleChart n c hc x = c • x := rfl

private theorem scaleChart_source (n : ℕ) (c : ℂ) (hc : c ≠ 0) :
    (scaleChart n c hc).source = univ := rfl

private theorem scaleChart_target (n : ℕ) (c : ℂ) (hc : c ≠ 0) :
    (scaleChart n c hc).target = univ := rfl

private theorem sectionFunction_scale (n : ℕ) (s : Finset (Fin (n + 2)))
    (m : Fin (n + 2) → ℕ) (a : Model (n + 2) → ℂ) (c : ℂ)
    (x : Model (n + 2)) :
    SNCSectionCapacity.sectionFunction n s m a (c • x) =
      SNCSectionCapacity.sectionFunction n s m
        (fun z => a (c • z) * ∏ i ∈ s, c ^ m i) x := by
  simp only [SNCSectionCapacity.sectionFunction, map_smul, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib]
  ring

section Geometry
variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  {V : M → Type v} [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]

/-- Genuine pointwise SNC normal form on an arbitrary native chart source.
No radius, finite cover, metric, cutoff or capacity conclusion is a field. -/
structure LocalSNCChartAt
    (σ : HolSection (E := Model (n + 2)) (V := V)) (x : M) where
  /-- Original holomorphic partial chart. -/
  q : PartialDiffeomorph 𝓘(ℂ, Model (n + 2)) 𝓘(ℂ, Model (n + 2))
    (Model (n + 2)) M ∞
  /-- The coordinate origin lies in the chart source. -/
  zero_mem : (0 : Model (n + 2)) ∈ q.source
  /-- The chart is centered at the given manifold point. -/
  center : q 0 = x
  /-- The actual globally specified local-frame section. -/
  e : ∀ y : M, V y
  /-- Native rank-one frame regularity on the chart target. -/
  frame : IsLocalFrameOn 𝓘(ℂ, Model (n + 2)) ℂ ∞
    (fun _ : Fin 1 => e) q.target
  /-- Coordinates defining the local divisor. -/
  s : Finset (Fin (n + 2))
  /-- The original coordinate multiplicities. -/
  m : Fin (n + 2) → ℕ
  /-- Every selected divisor multiplicity is positive. -/
  multiplicity_pos : ∀ i ∈ s, 0 < m i
  /-- The actual holomorphic unit in these coordinates. -/
  a : Model (n + 2) → ℂ
  /-- Holomorphic smoothness of the unit on the source. -/
  unit_smooth : ContDiffOn ℂ ∞ a q.source
  /-- The unit is nonvanishing throughout the source. -/
  unit_ne_zero : ∀ z ∈ q.source, a z ≠ 0
  /-- Literal native coefficient equality with the unit times coordinate monomials. -/
  coeff_eq : ∀ z ∈ q.source,
    frame.coeff 0 (q z) (σ (q z)) =
      SNCSectionCapacity.sectionFunction n s m a z

omit [∀ x, Module ℝ (V x)] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
/-- Normalize a genuine local SNC chart by complex-linear rescaling, preserving its center. -/
theorem LocalSNCChartAt.exists_normalized
    {σ : HolSection (E := Model (n + 2)) (V := V)} {x : M}
    (l : LocalSNCChartAt σ x) :
    ∃ d : SNCData σ Unit, d.r () = 1/4 ∧ d.R () = 1/2 ∧ d.q () 0 = x := by
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (l.q.open_source.mem_nhds l.zero_mem)
  let c : ℂ := ρ
  have hc : c ≠ 0 := by
    change (ρ : ℂ) ≠ 0
    exact_mod_cast ne_of_gt hρ
  let q' := (scaleChart n c hc).trans l.q
  have hsrc (z : Model (n + 2)) : z ∈ q'.source ↔ c • z ∈ l.q.source := by
    change (z ∈ (scaleChart n c hc).source ∧ scaleChart n c hc z ∈ l.q.source) ↔ _
    simp only [scaleChart_source, mem_univ, scaleChart_apply, true_and]
  have hq (z : Model (n + 2)) : q' z = l.q (c • z) := rfl
  have hball : Metric.closedBall (0 : Model (n + 2)) (1/2) ⊆ q'.source := by
    intro z hz
    apply (hsrc z).2
    apply hρsub
    have hz' : ‖z‖ ≤ (1/2 : ℝ) := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    have hc_norm : ‖c‖ = ρ := by simp [c, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hc_norm]
    nlinarith
  refine ⟨{
    q := fun _ => q'
    Ω := fun _ => ⟨q'.source, q'.open_source⟩
    source_subset := fun _ => Subset.rfl
    r := fun _ => 1/4
    R := fun _ => 1/2
    r_pos := fun _ => by norm_num
    r_lt_R := fun _ => by norm_num
    R_le := fun _ => le_rfl
    closedBall_subset := fun _ => hball
    W := fun _ => ⟨l.q.target, l.q.open_target⟩
    mapsTo_frame := fun _ z hz => by
      change l.q (c • z) ∈ l.q.target
      exact l.q.toPartialEquiv.map_source ((hsrc z).1 hz)
    e := fun _ => l.e
    frame := fun _ => l.frame
    s := fun _ => l.s
    m := fun _ => l.m
    multiplicity_pos := fun _ => l.multiplicity_pos
    a := fun _ z => l.a (c • z) * ∏ i ∈ l.s, c ^ l.m i
    unit_smooth := fun _ => by
      change ContDiffOn ℂ ∞
        (fun z => l.a (scaleLinear n c hc z) * ∏ i ∈ l.s, c ^ l.m i) q'.source
      exact (l.unit_smooth.comp (scaleLinear n c hc).contDiff.contDiffOn
        (fun z hz => (hsrc z).1 hz)).mul contDiffOn_const
    unit_ne_zero := fun _ z hz =>
      mul_ne_zero (l.unit_ne_zero _ ((hsrc z).1 hz))
        (Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ hc))
    coeff_eq := fun _ z hz => by
      change l.frame.coeff 0 (q' z) (σ (q' z)) = _
      rw [hq, l.coeff_eq _ ((hsrc z).1 hz)]
      exact sectionFunction_scale n l.s l.m l.a c z
    }, rfl, rfl, ?_⟩
  change l.q (c • (0 : Model (n + 2))) = x
  simpa only [smul_zero] using l.center

private def gatherNormalized {α β : Type*}
    {σ : HolSection (E := Model (n + 2)) (V := V)}
    (d : α → SNCData σ Unit) (f : β → α) : SNCData σ β where
  q i := (d (f i)).q ()
  Ω i := (d (f i)).Ω ()
  source_subset i := (d (f i)).source_subset ()
  r i := (d (f i)).r ()
  R i := (d (f i)).R ()
  r_pos i := (d (f i)).r_pos ()
  r_lt_R i := (d (f i)).r_lt_R ()
  R_le i := (d (f i)).R_le ()
  closedBall_subset i := (d (f i)).closedBall_subset ()
  W i := (d (f i)).W ()
  mapsTo_frame i := (d (f i)).mapsTo_frame ()
  e i := (d (f i)).e ()
  frame i := (d (f i)).frame ()
  s i := (d (f i)).s ()
  m i := (d (f i)).m ()
  multiplicity_pos i := (d (f i)).multiplicity_pos ()
  a i := (d (f i)).a ()
  unit_smooth i := (d (f i)).unit_smooth ()
  unit_ne_zero i := (d (f i)).unit_ne_zero ()
  coeff_eq i := (d (f i)).coeff_eq ()

omit [∀ x, Module ℝ (V x)] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))] in
/-- A compact set with genuine pointwise SNC charts has a finite normalized native cover. -/
theorem exists_finite_normalized
    {σ : HolSection (E := Model (n + 2)) (V := V)}
    (K : Set M) (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, Nonempty (LocalSNCChartAt σ x)) :
    ∃ (N : ℕ) (d : SNCData σ (Fin N)),
      (∀ i : Fin N, d.r i = 1/4 ∧ d.R i = 1/2 ∧ d.q i 0 ∈ K) ∧
      (∀ x ∈ K, ∃ i : Fin N,
        x ∈ d.q i '' Metric.ball (0 : Model (n + 2)) (d.r i / 2)) := by
  classical
  have hn (x : K) : ∃ d : SNCData σ Unit,
      d.r () = 1/4 ∧ d.R () = 1/2 ∧ d.q () 0 = x.val :=
    (Classical.choice (hlocal x x.property)).exists_normalized
  choose d hr hR hcenter using hn
  let U (x : K) : Set M := (d x).q () '' Metric.ball (0 : Model (n + 2)) (1/8)
  have hUo (x : K) : IsOpen (U x) := by
    apply ((d x).q ()).toOpenPartialHomeomorph.isOpen_image_of_subset_source Metric.isOpen_ball
    intro z hz
    apply (d x).source_subset ()
    apply (d x).closedBall_subset ()
    rw [hR x]
    change dist z 0 ≤ (1/2 : ℝ)
    exact le_trans (le_of_lt hz) (by norm_num)
  have hKU : K ⊆ ⋃ x : K, U x := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩
    exact ⟨0, by simp, hcenter ⟨x,hx⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hUo hKU
  let f : Fin F.card → K := fun i => (F.equivFin.symm i).val
  refine ⟨F.card, gatherNormalized d f, ?_, ?_⟩
  · intro i
    change (d (f i)).r () = 1/4 ∧ (d (f i)).R () = 1/2 ∧ (d (f i)).q () 0 ∈ K
    exact ⟨hr (f i), hR (f i), by rw [hcenter (f i)]; exact (f i).property⟩
  · intro x hx
    obtain ⟨y, hy⟩ := mem_iUnion.mp (hF hx)
    obtain ⟨hyF, hxy⟩ := mem_iUnion.mp hy
    refine ⟨F.equivFin ⟨y, hyF⟩, ?_⟩
    change x ∈ (d (f (F.equivFin ⟨y,hyF⟩))).q () ''
      Metric.ball 0 ((d (f (F.equivFin ⟨y,hyF⟩))).r () / 2)
    have hf : f (F.equivFin ⟨y,hyF⟩) = y := by simp [f]
    rw [hf, hr y]
    simpa only [U, show (1/4 : ℝ)/2 = 1/8 by norm_num] using hxy

end Geometry

/-- The whole finite normalized native chart producer, with explicit original contexts. -/
def NativeContract : Prop :=
  ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model (n + 2)) M]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [IsManifold 𝓘(ℂ, Model (n + 2)) ∞ M] [IsManifold 𝓘(ℝ, Model (n + 2)) ∞ M]
  (V : M → Type v) [TopologicalSpace (TotalSpace ℂ V)]
  [∀ x, TopologicalSpace (V x)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousConstSMul ℝ (V x)]
  [FiberBundle ℂ V] [VectorBundle ℂ ℂ V] [VectorBundle ℝ ℂ V]
  [ContMDiffVectorBundle ∞ ℂ V 𝓘(ℂ, Model (n + 2))]
  (σ : HolSection (E := Model (n + 2)) (V := V))
  (K : Set M), IsCompact K →
  (∀ x ∈ K, Nonempty (LocalSNCChartAt σ x)) →
  ∃ (N : ℕ) (d : SNCData σ (Fin N)),
    (∀ i : Fin N, d.r i = 1/4 ∧ d.R i = 1/2 ∧ d.q i 0 ∈ K) ∧
    (∀ x ∈ K, ∃ i : Fin N,
      x ∈ d.q i '' Metric.ball (0 : Model (n + 2)) (d.r i / 2))
/-- The complete approved finite-chart producer on the original manifold and bundle. -/
theorem native_contract : NativeContract.{u,v} := by
  intro n M _ _ _ _ _ _ _ _ V _ _ _ _ _ _ _ _ _ _ _ _ σ K hK hlocal
  exact exists_finite_normalized K hK hlocal

end DifferentialGeometry.ComplexDifferential.FiniteSNCChartCover
