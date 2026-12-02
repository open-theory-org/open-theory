# OpenTheory Assumption-Space Treemap

<!-- Generated deterministically from atlas/graph.json by tools/generative/views.py -->

- **[root]** OpenTheory Assumption Space (sig0)
  - **[context]** ctx_bare
  - **[context]** ctx_top
  - **[context]** ctx_metric
  - **[context]** ctx_meas
  - **[context]** ctx_prob
  - **[context]** ctx_cost
  - **[context]** ctx_borel_prob
  - **[context]** ctx_full
    - **[closure_class]** ⊤ (empty assumptions) (consistency=`witnessed`)
      - **[closure_class]** MeasurableXY(f) (consistency=`unknown`)
        - **[closure_class]** ContinuousXY(f) (consistency=`witnessed`)
          - **[closure_class]** LipschitzXY(L₁, f) (consistency=`witnessed`)
            - **[closure_class]** LipschitzXY(L₁, f) ∧ ¬(LipschitzXY(L₁, f)) (consistency=`refuted-inconsistent`)
            - **[closure_class]** LipschitzXY(L₁, f) ∧ LipschitzYZ(L₂, g) (consistency=`witnessed`)
      - **[closure_class]** ContinuousXZ(compXYZ(g, f)) (consistency=`witnessed`)
        - **[closure_class]** ContinuousYZ(g) ∧ ContinuousXY(f) (consistency=`witnessed`)
        - **[closure_class]** ⊥ (consistency=`refuted-inconsistent`)
        - **[closure_class]** LipschitzXZ(nnrealMul(L₂, L₁), compXYZ(g, f)) (consistency=`witnessed`)
      - **[closure_class]** ProbLeX(E₂, δ₂) (consistency=`witnessed`)
        - **[closure_class]** ProbLeX(E₁, δ₁) ∧ ProbLeX(E₂, δ₂) (consistency=`witnessed`)
      - **[closure_class]** CostLeYZ(g, B₂) (consistency=`witnessed`)
        - **[closure_class]** CostLeYZ(g, B₂) ∧ CostLeXY(f, B₁) (consistency=`witnessed`)
      - **[closure_class]** LipschitzYZ(L₂, g) (consistency=`witnessed`)
      - **[closure_class]** CostLeXY(f, B₁) (consistency=`witnessed`)
      - **[closure_class]** (LipschitzXY(L₁, f) ∧ ¬(LipschitzXY(L₁, f))) (consistency=`refuted-inconsistent`)
      - **[closure_class]** ProbLeX(E₁, δ₁) (consistency=`witnessed`)
