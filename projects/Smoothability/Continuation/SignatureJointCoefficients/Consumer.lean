import Continuation.SignatureJointCoefficients.All
/-! Joint coefficient consumers for actual diagonal sections and compact coordinate bounds. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure IndexTheory
open scoped Manifold ContDiff Topology

-- The retained closed-ball margin maps into the new actual target and has the original inverse.
example {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormedAddCommGroup E]
    (e : OpenPartialHomeomorph (X × E) Y) {c : X} (hc : (c, 0) ∈ e.source)
    {W : Set (X × E)} (hW : IsOpen W) (hcW : (c, 0) ∈ W) :
    ∃ S : Set X, c ∈ S ∧ ∃ r > 0, ∃ χ : OpenPartialHomeomorph (X × E) Y,
      χ.source ⊆ W ∧ ∀ z ∈ S ×ˢ Metric.closedBall 0 r,
        e z ∈ χ.target ∧ e.symm (e z) = z := by
  obtain ⟨S, -, hcS, r, hr, χ, -, hs, _, hf, hi, hm⟩ :=
    e.exists_restrOpen_prod_ball hc hW hcW
  refine ⟨S, hcS, r, hr, χ, fun z hz => (hs hz).2, ?_⟩
  intro z hz
  have ht := χ.map_source (hm hz)
  rw [hf z] at ht
  refine ⟨ht, ?_⟩
  rw [← hi, ← hf z]
  exact χ.left_inv (hm hz)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The original diagonal coefficient itself is jointly smooth in center and initial form.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    ∃ S : Set M, IsOpen S ∧ c ∈ S ∧ ∀ n : ℕ,
      ContMDiffOn (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z => (⟨z.1, radialHeatCoefficientSection g z.1 n (f.symmL ℝ z.1 z.2) z.1⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
            (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) (S ×ˢ univ) := by
  obtain ⟨S, hS, hcS, -, r, -, χ, -, -, -, -, -, -, -, -, hz, -, -, -, T, -, -, hC, heq⟩ :=
    exists_joint_radial_twoForm_heat_coefficients g e f hc hcf
  refine ⟨S, hS, hcS, fun n => ?_⟩
  have h := (hC n).comp ((contMDiff_id.prodMk contMDiff_fst).contMDiffOn (s := S ×ˢ univ))
    (fun z hz' => (hz z.1 hz'.1).1)
  apply h.congr
  intro z hz'
  exact congrArg (fun a : TangentSpace I z.1 [⋀^Fin 2]→L[ℝ] ℝ =>
    (⟨z.1, a⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    (heq z.1 hz'.1 z.2 n).self_of_nhds.symm

-- Every finite order has a smooth representative with compact bounds in the same form chart.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    ∃ D : Set (M × M), IsOpen D ∧ (c, c) ∈ D ∧
      ∃ C : ℕ → M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ∀ q,
          TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ n a, ∀ᶠ q in 𝓝 c, C n c a q =
          radialHeatCoefficientSection g c n (f.symmL ℝ c a) q) ∧
        ∀ n, ∀ K : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M), IsCompact K →
          (∀ z ∈ K, (z.1.1, z.2) ∈ D) → ∃ B : ℝ, ∀ z ∈ K,
            ‖(f (⟨z.2, C n z.1.1 z.1.2 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))).2‖ ≤ B := by
  obtain ⟨S, -, hcS, -, r, -, χ, -, -, -, -, -, -, -, hout, hz, -, -, -, T, -, -, hC, heq⟩ :=
    exists_joint_radial_twoForm_heat_coefficients g e f hc hcf
  let C := fun n x a => bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) (fun v => expMap g x (e.symmL ℝ x v))
    (fun q => (χ.symm (x, q)).2)
    (normalizedParamDensity g (fun v => expMap g x (e.symmL ℝ x v))) (T x) a n
  refine ⟨χ.target, χ.open_target, (hz c hcS).1, C,
    fun n a => heq c hcS a n, ?_⟩
  intro n K hK hsub
  have hc := (f.continuousOn.comp (hC n).continuousOn
    (fun z hz' => f.mem_source.mpr (hout (z.1.1, z.2) hz'))).snd
  exact hK.exists_bound_of_continuousOn (hc.mono hsub)

-- Agreement holds on one neighborhood simultaneously through a requested finite order.
example (g : SmoothRiemannianMetric I M)
    (e : Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e]
    (f : Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f] {c : M} (hc : c ∈ e.baseSet) (hcf : c ∈ f.baseSet) :
    ∃ χ : OpenPartialHomeomorph (M × E) (M × M), (c, c) ∈ χ.target ∧
      (∀ z ∈ χ.source, χ z = (z.1, expMap g z.1 (e.symmL ℝ z.1 z.2))) ∧
      ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
        ∀ a N, ∀ᶠ q in 𝓝 c, ∀ j ≤ N,
          bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) (fun v => expMap g c (e.symmL ℝ c v))
            (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g (fun v => expMap g c (e.symmL ℝ c v))) (T c) a j q =
          radialHeatCoefficientSection g c j (f.symmL ℝ c a) q := by
  obtain ⟨S, -, hcS, -, r, -, χ, -, hf, -, -, -, -, -, -, hz, -, -, -, T, -, -, -, heq⟩ :=
    exists_joint_radial_twoForm_heat_coefficients g e f hc hcf
  refine ⟨χ, (hz c hcS).1, hf, T, fun a N => ?_⟩
  induction N with
  | zero =>
    filter_upwards [heq c hcS a 0] with q hq
    intro j hj
    simpa only [Nat.le_zero.mp hj] using hq
  | succ N ih =>
    filter_upwards [ih, heq c hcS a (N + 1)] with q hq hh
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact hh
    · exact hq j (Nat.le_of_lt_succ hj)
