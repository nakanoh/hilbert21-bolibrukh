# Hilbert21　14モジュールの依存関係と公開仕様

基準は Batch 8 の `audit/H21.md` です。全14モジュールの構成と受け渡し条件を記録します。定理の型は実装ファイルから抜粋しています。型クラスやローカル記法は対応するファイルで定義されています。

## 1　依存表

全ファイルを `Hilbert21/` 以下に置き、名前空間を `Hilbert21` とします。直接依存はプロジェクト内の import に限ります。各ファイルは `module` で始め、公開型の供給元を `public import` します。集約用の `Hilbert21.lean` はクライアント専用です。個別モジュールから集約ファイルを import すると循環するため、依存先には使いません。

| ID | ファイル | 直接依存 | Wave | 行数 | 主な出力 |
|---|---|---|---:|---:|---|
| 01 | [Problem.lean](Hilbert21/Problem.lean) | なし | 1 | 1,434 | 輸送、適合性、実現、固定行列 |
| 02 | [MatrixCalculus.lean](Hilbert21/MatrixCalculus.lean) | なし | 1 | 1,100 | 成分、微分、逆、定数性、ノルム、小行列式 |
| 03 | [DiskPicard.lean](Hilbert21/DiskPicard.lean) | 02 | 2 | 162 | 円板内の基本解と双対解 |
| 04 | [HalfPlane.lean](Hilbert21/HalfPlane.lean) | 03 | 3 | 144 | 上下の非極点を覆う開集合上の解 |
| 05 | [Transport.lean](Hilbert21/Transport.lean) | 01, 04 | 4 | 97 | 正規化された三区間の比較 |
| 06 | [RationalData.lean](Hilbert21/RationalData.lean) | 01 | 2 | 92 | 3組の定数基底と行列式 |
| 07 | [LogFactor.lean](Hilbert21/LogFactor.lean) | 02 | 2 | 143 | 対数因子、積則、微分、枝の差 |
| 08 | [LocalGauge.lean](Hilbert21/LocalGauge.lean) | 06, 07 | 4 | 119 | 一価可逆な局所行列と方程式 |
| 09 | [Growth.lean](Hilbert21/Growth.lean) | 02 | 2 | 138 | 放射方向の評価と有理型性 |
| 10 | [ColumnOrders.lean](Hilbert21/ColumnOrders.lean) | 09 | 3 | 179 | 整数位数、非零先頭列、漸化式 |
| 11 | [LeadingBasis.lean](Hilbert21/LeadingBasis.lean) | 02 | 2 | 147 | 先頭列の独立性と跡 |
| 12 | [MinorRatio.lean](Hilbert21/MinorRatio.lean) | 02, 06 | 3 | 51 | 小行列式比の変換、非消滅、因数分解 |
| 13 | [ThreeCharts.lean](Hilbert21/ThreeCharts.lean) | 05, 08, 12 | 5 | 319 | 大域スカラーと3点の局所データ |
| 14 | [Obstruction.lean](Hilbert21/Obstruction.lean) | 10, 11, 13 | 6 | 170 | `NoRealization` と全称命題の否定 |

行数はコメントと空行を含めて計測しました。依頼の実装順に合わせて 06 を第2段階に置き、各段階の中でも1本追加するごとにビルドを通しました。すべての依存元が先の段階にあります。

## 2　共通規約

- `Mat` は `Matrix (Fin 4) (Fin 4) ℂ`、`Vec` は複素4列ベクトルです。01 では同じ行列型をローカル記法 `Mat4` で書きます。06 では同じ型に `M₄` を使います。
- 添字は 0, 1, 2, 3 です。`U.col j` を第 $j$ 列と書きます。`J` は超対角だけが1の行列、$h=2\pi i$、$\beta=h^{-1}$、$H_\alpha=\alpha I+\beta J$ です。`J` は 07 で公開し、06 は指数多項式の値を直接与えます。08 の `jump_shift` 内で `expJ1 = nilExp 1` を証明しています。09 は右係数を任意の行列で受け取り、10 と 11 は $\beta$ と各列の式を引数で受け取ります。
- $D(c,R)$ は開円板、$D_R^*=D(0,R)\setminus\{0\}$、$\Omega=\mathbb C\setminus\{0,1\}$ です。`Frame F s Y` は $s$ の各点で `IsUnit (Y z)` と `HasDerivAt Y (F z * Y z) z` が成立することです。03 がこの述語を公開します。08 は 03 に依存しないため局所条件を直接受け取ります。
- 局所等式は半径を縮めて共通に使えるよう、必要に応じて `∀ᶠ w in 𝓝[≠] (0 : ℂ), ...` として渡します。正則性は開集合上の `DifferentiableOn ℂ` または点での `AnalyticAt ℂ` です。行列ノルムには `open scoped Matrix.Norms.Operator` を指定します。

## 3　Wave 1 の確定インターフェース

### 01　Problem

`SegmentTransport P Q a b X Z` は、線分全体で $0,1$ を避け、$[0,1]$ で連続な行列曲線 $Y$ が存在し、$Y(0)=X,\ Y(1)=Z$ かつ内部で
$$
Y'(t)=\big((b-a)\cdot F(a+t(b-a))\big)Y(t),\qquad F(z)=z^{-1}P+(z-1)^{-1}Q
$$
を満たすことです。極を避ける条件により、体上で全域定義された逆数が極で意味を持つことを防ぎます。`prescribed_loops_avoid_poles` は指定した全辺でこの条件を証明します。

| 用途 | 公開宣言と結論 |
|---|---|
| 線分を任意の $t\in[0,1]$ で分割、再接続 | `SegmentTransport.split_iff`、`join`。中間点は `segPoint a b t` |
| 一般の折れ線、逆走、定数右乗算 | `SegmentTransport.comp`、`reverse`、`mul_const`、`PolygonalTransport.append_iff` |
| 端点の一意性、可逆性 | `SegmentTransport.unique`、`unique_start`、`isUnit_iff`、`SegmentSolution.isUnit_at` |
| ループの必要条件 | `LoopRealization.compatible` が `CompatibleMonodromy M₁ M₀ MInf` を返す |
| 上下の接続 | `realization_iff_crossings`、`jump_point` |
| 固定データ | `matABC_data : CompatibleData matA matB matC`、`matABC`、`matCAB`、`matAB_inv` |
| 冪零性 | `T_matA_fourth`、`T_matB_fourth`、`T_matC_fourth` と各 `_cube_ne` |

`CompatibleMonodromy` は3個の可逆性と積の条件です。`CompatibleData` はさらに平面保存、全体と左上の行列式、各 `SingleBlock` を要求します。後者の追加条件は具体例で証明しました。任意の実現にこれらの追加条件を要求していません。

`LoopRealization P Q X M₀ M₁ MInf` は `IsUnit X` と、次の3つの `LoopTransport` の組です。

| 極 | 頂点を通る順序 | 終値 | 固定例 |
|---|---|---|---|
| $0$ | $i,-1,-i,1/2,i$ | $X M_0$ | $X B$ |
| $1$ | $i,1/2,-i,2,i$ | $X M_1$ | $X A$ |
| $\infty$ | $i,2,-i,-1,i$ | $X M_\infty$ | $X C$ |

最初のループ後に次の解を右から $M_0$ 倍して接続するため、合成の積は $M_1M_0$ です。`LoopRealization.product` は $M_\infty(M_1M_0)=I$ を導きます。`changeBasis` の共役は3個とも共通です。

```lean
def NoRealization : Prop :=
  ∀ P Q Y₀, ¬ LoopRealization P Q Y₀ matB matA matC
```

### 02　MatrixCalculus

`hasDerivAt_mat_*`、`hasDerivWithinAt_mat_*`、`differentiableOn_mat_*` の各系列で `add`、`sub`、`smul`、`mul`、`inv`、`mulVec` を公開します。`hasDerivAt_mat_col_iff`、`hasDerivAt_mat_entry_iff`、`hasDerivAt_matOfCols` などで成分・列・行列を往復できます。変数が実数でも複素数でも積の順序を維持します。

| 利用側 | 公開名 | 保証 |
|---|---|---|
| 03 | `mat_two_sided_bound`、`dual_solution_isUnit` | 左右共通の反復上界、$VU=I$ を一点から領域全体へ延長 |
| 04, 05 | `solution_eqOn`、`solution_eq_mul`、`solution_in_frame_Icc` | 開連結領域の比較、端点の微分を仮定しない区間比較 |
| 07, 08 | `hasDerivAt_mat_inv`、`hasDerivAt_mat_intertwine`、`hasDerivAt_mat_ode_comp` | 逆の微分、二つの積の中間項の相殺、座標変換 |
| 09 | `hasDerivAt_mat_comp_radial`、`mat_norm_gauge_le`、`mat_norm_col_le` | 放射方向での符号と成長上界 |
| 10, 11 | `deriv_mat_gauge_col`、`matOfCols`、`mat_trace_intertwine` | 列方程式と跡の基底変換 |
| 12, 13 | `exists_minor2_ne_zero`、`differentiableOn_minor2_ratio`、`hasDerivAt_mat_det_ode` | 可逆な基点の非零小行列式、正則な比、行列式の微分 |

`coefficient_bound` の仮定は閉性、有界性、全点での極回避です。`coefficient_norm_le_of_margin` は中心から各極までの距離と半径の差で上界を明記します。`fuchs = coefficient`、`firstMinor = minor2`、`topDet = leadingMinor` はすべて定義的等式であり、外部から両方を import して `rfl` を検証します。

## 4　実装した公開インターフェース

各ブロックはソースにある定理の宣言部です。`Frame` などの述語の意味は本文で定めます。論理的に必要な仮定は引数側に置きます。

### 03　DiskPicard

```lean
theorem diskPicard (F : ℂ → Mat) (c z₀ : ℂ) (R K : ℝ)
    (hz : z₀ ∈ ball c R) (hk : 0 ≤ K)
    (hd : DifferentiableOn ℂ F (ball c R))
    (hb : ∀ z ∈ ball c R, ‖F z‖ ≤ K) :
    ∃ U V : ℂ → Mat, U z₀ = 1 ∧ V z₀ = 1 ∧ Frame F (ball c R) U ∧
      ∀ z ∈ ball c R, HasDerivAt V (-(V z * F z)) z ∧ V z = (U z)⁻¹

theorem diskFrame (F : ℂ → Mat) (c z₀ : ℂ) (R : ℝ) (X : Mat)
    (hx : IsUnit X) (hz : z₀ ∈ ball c R)
    (hd : DifferentiableOn ℂ F (ball c R))
    (hb : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ ball c R, ‖F z‖ ≤ K) :
    ∃ Y : ℂ → Mat, Y z₀ = X ∧ Frame F (ball c R) Y
```

円板の中心 $c$ と初期点 $z_0$ は独立です。原始関数の積分定数を $z_0$ で合わせ、左右の反復を $K^n|z-z_0|^n/n!$ で抑えます。$|z-z_0|\le 2R$ から関数列と導関数列の一様収束に十分な上界を得ます。導関数列の上界と初期点での収束を `hasDerivAt_tsum_of_isPreconnected` に渡します。`dual_solution_isUnit` を使って逆を同定し、最後に $X$ を右から掛けます。

### 04　HalfPlane

```lean
theorem halfPlaneFrame (up : Bool) (P Q X : Mat) (hx : IsUnit X) :
    ∃ (s : Set ℂ) (Y : ℂ → Mat), IsOpen s ∧ Side up ⊆ s ∧
      s ⊆ {z | z ≠ 0 ∧ z ≠ 1} ∧ Y (base up) = X ∧ Frame (coefficient P Q) s Y

theorem frameComparison (F U V : ℂ → Mat) (s : Set ℂ)
    (ho : IsOpen s) (hc : IsPreconnected s) (hu : Frame F s U) (hv : Frame F s V)
    (z₀ : ℂ) (hz : z₀ ∈ s) :
    ∀ z ∈ s, V z = U z * ((U z₀)⁻¹ * V z₀)
```

`Side up` は選んだ閉半平面と $\Omega$ の共通部分です。基点は上側で $i$、下側で $-i$ です。各点と基点を含み閉包が極を避ける円板を取り、重なる円板が共通の初期点を持つことを使います。実軸の非極点も開近傍ごと含めます。

### 05　Transport

```lean
theorem normalizedFrames (P Q X : Mat) (h : LoopRealization P Q X matB matA matC) :
    ∃ (s t : Set ℂ) (U V : ℂ → Mat), NormalizedFrames P Q X s t U V
```

`NormalizedFrames` は 04 の上下の開被覆と基本解、$U(i)=X$、および実軸の各非極点 $x$ の開近傍での $V=U D(x)$ を束ねます。$D$ は左・中央・右で順に $I,B,AB$ です。`LoopRealization.crossings` から下側の共通初期値を受け、`jump_point` で3標本を固定します。各実区間の連結性と小円板上の `frameComparison` で比較を近傍まで延長します。単に3標本の等式を返すだけでは局所貼合せができません。

### 06　RationalData

```lean
theorem basisA : BasisData matA 0 SA 1 1

theorem basisB : BasisData matB 0 SB 9 9

theorem basisC : BasisData matC (1/2) SC 256 64
```

`BasisData G α S δ τ` は `PreservesPlane S`、`IsUnit S`、$\det S=\delta$、`topDet S = τ`、$\tau\ne 0$ と
$$G S=\exp(h\alpha)\cdot \bigl(S(I+J+J^2/2+J^3/6)\bigr)$$
の組です。$T=T_G$、$N=T-T^2/2+T^3/3$ と置き、$S=(N^3v,N^2v,Nv,v)$ を使います。$v$ は A, B で添字3、C で添字2の標準基底です。06 はこの方法で得た定数行列の成分を明記し、必要な行列等式を直接計算で検証します。

### 07　LogFactor

```lean
theorem nilExp_add (x y : ℂ) : nilExp (x+y) = nilExp x * nilExp y

theorem logFactor_add (α x y : ℂ) : E α (x+y) = E α x * E α y

theorem logFactor_inv (α t : ℂ) : IsUnit (E α t) ∧ (E α t)⁻¹ = E α (-t)

theorem logFactor_deriv (α t : ℂ) : HasDerivAt (E α) (-(E α t * H α)) t

theorem logFactor_shift (α t : ℂ) :
    E α (t+period) = Complex.exp (-(period*α)) • (nilExp (-1) * E α t)

theorem logFactor_det (α t : ℂ) :
    leadingMinor (E α t) ^ 2 = (E α t).det ∧ (E α t).det ≠ 0

theorem logFactor_plane (α t : ℂ) (i j : Fin 4) (hi : 2 ≤ i.val) (hj : j.val < 2) :
    E α t i j = 0
```

`nilExp s` は $I+sJ+s^2J^2/2+s^3J^3/6$ で定義します。$E(\alpha,t)=e^{-\alpha t}\cdot\operatorname{nilExp}(-t/h)$ です。07 では 01 の平面述語を参照せず、左下ブロックの各成分を直接返します。負の実軸近傍では $\log(-w)\pm\pi i$ が両側の枝になり、差が $h$ になることを `logBranchJump` として公開します。

### 08　LocalGauge

```lean
theorem localGauge {R : ℝ} {L Zp Zm : ℂ → Mat} {DL DR G S : Mat} {α δ τ : ℂ}
    (hj : LocalJump R L Zp Zm DL DR)
    (hg : G = DR * DL⁻¹) (hs : BasisData G α S δ τ) :
    GaugeFrame R L (patched Zp Zm DR S α) (H α)
```

`LocalJump` は $D_R^*$ の上下各閉半分の各点における可逆解 $wZ'=LZ$、定数 $D_L,D_R$ の可逆性、左右の実軸近傍での $Z_-=Z_+D_{L,R}$ を要求します。正規化は明示的関数 `patched` で与えます。その定義は上側の $Z_+SE(\alpha,\log w)$ と下側の $Z_-D_R^{-1}SE(\alpha,\log w)$ です。負の実軸の近傍では 07 の別枝を使う表示とも一致します。`GaugeFrame` は $D_R^*$ 上の正則性、可逆性、$wW'=LW-WH_\alpha$ を表します。$D_LD_R^{-1}=G^{-1}$ により負の実軸でずれが打ち消されます。

### 09　Growth

```lean
theorem radialBound (R r : ℝ) (L W : ℂ → Mat) (D : Mat)
    (hr : 0 < r) (hlt : r < R) (hl : ContinuousOn L (ball 0 R))
    (hw : ScaledSystem R L W D) :
    ∃ M K : ℝ, 0 < M ∧ 0 ≤ K ∧ ∀ z ∈ punct r, ‖W z‖ ≤ M * (r / ‖z‖) ^ K

theorem regularize (R : ℝ) (L W : ℂ → Mat) (D : Mat) (hr : 0 < R)
    (hl : ContinuousOn L (ball 0 R)) (hw : ScaledSystem R L W D) :
    ∃ (p : ℕ) (V : ℂ → Mat), AnalyticAt ℂ V 0 ∧ V 0 = 0 ∧
      ∀ᶠ w in 𝓝[≠] (0:ℂ), V w = w ^ p • W w
```

`ScaledSystem` の条件は $D_R^*$ 上で $W$ が微分可能かつ $wW'=LW-WH$ であることです。$H$ は任意の定数行列です。$w=r\xi e^{-s}$ とすれば $dW/ds=WH-LW$ です。円周での初期上界と閉円板での係数上界は $\xi$ に依存しません。実数べきの評価後に整数 $p>K$ を選び、行列全体を一度に正則化します。

### 10　ColumnOrders

```lean
theorem columnOrders (R : ℝ) (L W : ℂ → Mat) (D : Mat) (α β : ℂ)
    (hr : 0 < R) (hl : DifferentiableOn ℂ L (ball 0 R))
    (hw : ScaledSystem R L W D) (hi : ∀ z ∈ punct R, IsUnit (W z))
    (hb : β ≠ 0) (hh : UpperJordan D α β) :
    ∃ (m : Fin 4 → ℤ) (U : ℂ → Mat), AnalyticAt ℂ U 0 ∧ Antitone m ∧
      (∀ j, (U 0).col j ≠ 0) ∧
      (∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ j, (W z).col j = z ^ (m j) • (U z).col j) ∧
      OrderRecurrence (L 0) α β m (U 0).col
```

`UpperJordan` は対角 $\alpha$、超対角 $\beta$、その他零の行列による作用を、任意の行列の列に対して記述した条件です。`OrderRecurrence` は $v_j=(U(0))_j$ として
$$
L(0)v_j=(m_j+\alpha)v_j+
\begin{cases}\beta v_{j-1}&j>0,\ m_{j-1}=m_j,\\0&\text{その他}\end{cases}
$$
を表します。先頭係数は列単位で取り、可逆性から各列の零関数の場合を除きます。$j>0$ に対し $\beta w^{-m_j}W_{j-1}$ が原点で連続に延長できることと直前の先頭係数が非零であることから、$m_{j-1}\ge m_j$ を得ます。ここでは先頭4列の独立性を入力にしません。

### 11　LeadingBasis

```lean
theorem leadingBasis (L₀ : Mat) (α β : ℂ) (m : Fin 4 → ℤ) (v : Fin 4 → Vec)
    (hb : β ≠ 0) (hm : Antitone m) (hv : ∀ j, v j ≠ 0)
    (h0 : L₀ *ᵥ v 0 = ((m 0 : ℂ) + α) • v 0)
    (hs : ∀ i : Fin 3, L₀ *ᵥ v i.succ =
      ((m i.succ : ℂ) + α) • v i.succ +
        (if m i.castSucc = m i.succ then β • v i.castSucc else 0)) :
    IsUnit (matOfCols v) ∧ L₀.trace = 4 * α + ∑ j, (m j : ℂ)
```

11 は 10 の型を import しません。14 で `OrderRecurrence` を先頭列と後続3列の式に展開します。先頭列行列 $X$ と上三角行列 $D$ について $L_0X=XD$ を使います。核のベクトルの末尾の成分から順に零であることを示します。同位数の区間内では超対角の非零性が矛盾を与え、区間の先頭では前方の対角値が異なるため後退代入ができます。可逆性が確定してから `mat_trace_intertwine` を適用します。

### 12　MinorRatio

```lean
theorem ratio_mul_right (Y R : Mat) (i j : Fin 4) (hr : PreservesPlane R) :
    ratio (Y * R) i j = topDet R ^ 2 / R.det * ratio Y i j

theorem ratio_nonzero (Y : Mat) (hy : IsUnit Y) : ∃ i j, ratio Y i j ≠ 0

theorem ratio_factor (Y U : Mat) (m : Fin 4 → ℤ) (w : ℂ) (hw : w ≠ 0)
    (hc : ∀ j, Y.col j = w ^ (m j) • U.col j) (i j : Fin 4) :
    ratio Y i j = w ^ (m 0 + m 1 - m 2 - m 3) * ratio U i j
```

`ratio Y i j` は `minor2 Y i j ^ 2 / Y.det` です。一般の平面保存行列との積を扱うため、`PlaneTransition.ratio_mul` より広い条件を使います。$w\ne0$ の下で各列の整数べきを分離します。ここでは位数の順序や極での正則性を要求しません。

### 13　ThreeCharts

```lean
theorem threeCharts (P Q X : Mat) (h : LoopRealization P Q X matB matA matC) :
    ∃ (i j : Fin 4) (f : ℂ → ℂ), DifferentiableOn ℂ f ordinarySet ∧
      f u = ratio X i j ∧ f u ≠ 0 ∧
      ChartWitness zeroChart P 0 (1/9) i j f ∧
      ChartWitness oneChart Q 0 1 i j f ∧
      ChartWitness infinityChart (-P-Q) (1/2) (1/16) i j f
```

`ChartWitness φ R₀ α c i j f` は、固定半径 $R=1/4$ とある $L,W$ について $L$ が $D(0,R)$ で正則、$L(0)=R_0$、`GaugeFrame R L W (H α)` および $D_R^*$ で $f(\varphi(w))=c\,\mathrm{ratio}(W(w),i,j)$ が成立することです。1組の行添字を基点で選び、3点に共通して使います。

| 極 | $z=\varphi(w)$ | $L(w)$ | $D_L$ | $D_R$ | $G$ | $d(S)^2/\det S$ | $c$ |
|---|---|---|---|---|---|---:|---:|
| $0$ | $w$ | $P+wQ/(w-1)$ | $I$ | $B$ | $B$ | 9 | $1/9$ |
| $1$ | $1+w$ | $Q+wP/(1+w)$ | $B$ | $AB$ | $A$ | 1 | $1$ |
| $\infty$ | $1/w$ | $-P-Q/(1-w)$ | $I$ | $(AB)^{-1}$ | $C$ | 16 | $1/16$ |

逆数座標は上半平面と下半平面を交換するため、無限遠で比較行列を逆にします。$W=Z_+SE$ と $d(E)^2=\det E$ から $\mathrm{ratio}(W)=d(S)^2 f/\det S$ となります。このため表の最後の列には逆数が現れます。13 は位数の解析を行わず、14 が 10 と接続できる正規化済みの方程式を返します。

### 14　Obstruction

```lean
theorem bolibrukh_noRealization : NoRealization

theorem strongRiemannHilbert_false :
    ¬ (∀ (A B C : Mat), CompatibleMonodromy A B C →
      ∃ P Q X, LoopRealization P Q X B A C)
```

`chartLimit` では 10 と 11 により $U(0)$ が可逆となり、`ratio_factor` の正則因子は原点の近傍で有界です。$e=m_0+m_1-m_2-m_3$ は非負です。有限2点で除去可能、無限遠で有界となるので Liouville の定理を適用します。基点で非零であるため、どの極でも $e>0$ はあり得ません。$m$ の単調性から各極で4つの位数は一致します。

その共通値を各極ごとに $n_0,n_1,n_\infty\in\mathbb Z$ と書くと、跡の加法性により $4(n_0+n_1+n_\infty)+2=0$ が必要です。整数で成立しないため、具体的な三つ組の実現が否定されます。`matABC_compatible` と組み合わせて全称命題を否定します。余分な特異点を許す系や非自明な束への拡張はこの命題に含みません。

## 5　証明の接続条件

| 境界 | 検査する条件 |
|---|---|
| 01 と 02 | 外部テストで係数、2種の小行列式、初期値、3ループの方向を照合済み |
| 03 と 04 | 任意の初期点で正規化でき、同じ基点を含む円板の共通部分で一致する |
| 05 と 08 | 実軸上の比較が開近傍で成立し、局所解を両側から貼り合わせられる |
| 06 と 07 | 超対角の向き、指数因子の符号、半整数の枝差が一致する |
| 09 と 10 | 有理型性を列単位で利用でき、整数べきの分解を同一近傍で取れる |
| 10 と 11 | 同位数のときだけ直前の列を加え、先頭列の独立性を循環仮定しない |
| 12 と 13 | 全ての極で同じ小行列式を使い、$S$ の変換係数を正しい向きに戻す |
| 14 | 最終定理の型は 01 の `NoRealization` そのものとし、$P,Q$ に追加の制約を置かない |

## 6　設計の参照先

- Batch 8 `audit/H21.md` の第1節から第6節。事前の予算に代えて完成版の実測行数を掲載しました。
- [Gontsov–Poberezhnyi, section 2, Theorem 2, Example 1](https://doi.org/10.1070/RM2008v063n04ABEH004547)
- [Ilyashenko–Yakovenko, section 18E](https://yakovenko.wordpress.com/wp-content/uploads/2008/03/sect-18-from-thebook.pdf)
