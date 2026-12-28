# hilbert21-bolibrukh

**ヒルベルト第21問題の強い Fuchs 系版に対する階数4の反例を、Lean 4.37.0 で証明しました。** 指定された3点以外に極を加えず、同一の可逆初期値から所定の3個の右作用を実現する複素行列 $P,Q$ は存在しません。

[最終定理](Hilbert21/Obstruction.lean) は [Wave 1 の命題](Hilbert21/Problem.lean) を直接証明します。別の Lean ファイルからも次の型で利用できます。

```lean
import Hilbert21
open Hilbert21

example : NoRealization := bolibrukh_noRealization
example : ∀ P Q X : Mat, ¬ LoopRealization P Q X matB matA matC :=
  bolibrukh_noRealization
example : ¬ (∀ (A B C : Mat), CompatibleMonodromy A B C →
    ∃ P Q X, LoopRealization P Q X B A C) :=
  strongRiemannHilbert_false
```

最後の命題でいう適合性は3行列の可逆性と $ABC=I$ です。固定三つ組がこれを満たすことも証明しています。余分な特異点や非自明なベクトル束を許す場合については、この命題から結論を出しません。

## 証明の範囲

**01 Problem** では $P,Q$ を任意の複素4次正方行列とし、$F(z)=P/z+Q/(z-1)$ とします。`SegmentTransport` は両極を避ける線分に沿って、閉区間で連続、内部で方程式を満たす曲線の存在と端点の一致を表します。指定経路の極回避、端点での片側微分、一意性、分割と再接続、逆走、定数右乗算、可逆性の保存を証明しました。

3ループは共通の可逆初期値 $X$ を使います。$u=i,\ d=-i,\ l=-1,\ m=1/2,\ r=2$ です。

| 極 | 頂点の順序 | 終値 | 局所指数 |
|---|---|---|---|
| $0$ | $u,l,d,m,u$ | $XB$ | $0$ |
| $1$ | $u,m,d,r,u$ | $XA$ | $0$ |
| $\infty$ | $u,r,d,l,u$ | $XC$ | $1/2$ |

`LoopRealization.product` は3本の輸送から $C(AB)=I$ を導きます。`LoopRealization.crossings` は下側の共通終値を持つ3経路を与え、`realization_iff_crossings` は逆方向を含む同値です。これは半平面上の貼合せで使う比較行列 $I,B,AB$ の順序を確定します。

固定した `matA`、`matB`、`matC` について、積 $ABC=CAB=I$、可逆性、先頭2平面の保存、全体と左上2次の行列式が1になることを証明しました。$T_G=\exp(-2\pi i\alpha)G-I$ について各 $T_G^4=0$ と $T_G^3\ne 0$ も含め、`matABC_data` でまとめて利用できます。

## 矛盾が生じる箇所

1. 上下の基本解を円板上の反復積分から構成します。線分に沿う一意性と実軸各区間の連結性により、比較行列はそれぞれ $I,B,AB$ です。
2. 基点で非零となる先頭2列の小行列式を1つ選び、その平方を全行列式で割った関数 $f$ を貼り合わせます。比較行列が先頭2平面を保存し、2種の行列式が1なので、この比は一致します。
3. 3極の局所表示では同じ行の組を使い、比の補正係数は順に $1/9,1,1/16$ となります。対数因子で一価にした行列の成長を評価し、4列の整数位数 $m_0\ge m_1\ge m_2\ge m_3$ と可逆な先頭係数行列を得ます。
4. 比の指数 $e=m_0+m_1-m_2-m_3$ が非負なので、有限2極で正則に延長でき、無限遠でも有限な極限を持ちます。Liouville の定理により $f$ は定数です。基点で非零であるため、どの極でも $e=0$ となり、4列の位数はその極で一致します。
5. 留数 $P,Q,-P-Q$ の跡は順に $4n_0,4n_1,4n_\infty+2$ です。和が零であることから $4(n_0+n_1+n_\infty)+2=0$ となり、整数性に反します。

## モジュールと実測行数

01 と 02 は Wave 1 のソースをバイト単位で保持しています。追加順は 03、06、07、09、11、04、10、12、05、08、13、14 です。1本ずつ追加して `lake build` が成功した後に次を組み込みました。直接依存と主な定理の型は [ARCHITECTURE.md](ARCHITECTURE.md) にあります。

| ID | ファイル | 行数 | 定理 | 明示的宣言 | 主な内容 |
|---|---|---:|---:|---:|---|
| 01 | [Problem.lean](Hilbert21/Problem.lean) | 1,434 | 171 | 201 | 輸送、適合性、実現、固定行列 |
| 02 | [MatrixCalculus.lean](Hilbert21/MatrixCalculus.lean) | 1,100 | 182 | 191 | 成分、微分、逆、定数性、ノルム、小行列式 |
| 03 | [DiskPicard.lean](Hilbert21/DiskPicard.lean) | 162 | 6 | 7 | 円板内の基本解と双対解 |
| 04 | [HalfPlane.lean](Hilbert21/HalfPlane.lean) | 144 | 9 | 16 | 上下の非極点を覆う開集合上の解 |
| 05 | [Transport.lean](Hilbert21/Transport.lean) | 97 | 3 | 5 | 正規化された三区間の比較 |
| 06 | [RationalData.lean](Hilbert21/RationalData.lean) | 92 | 3 | 8 | 3組の定数基底と行列式 |
| 07 | [LogFactor.lean](Hilbert21/LogFactor.lean) | 143 | 19 | 24 | 対数因子、積則、微分、枝の差 |
| 08 | [LocalGauge.lean](Hilbert21/LocalGauge.lean) | 119 | 4 | 9 | 一価可逆な局所行列と方程式 |
| 09 | [Growth.lean](Hilbert21/Growth.lean) | 138 | 6 | 8 | 放射方向の評価と有理型性 |
| 10 | [ColumnOrders.lean](Hilbert21/ColumnOrders.lean) | 179 | 6 | 10 | 整数位数、非零先頭列、漸化式 |
| 11 | [LeadingBasis.lean](Hilbert21/LeadingBasis.lean) | 147 | 2 | 3 | 先頭列の独立性と跡 |
| 12 | [MinorRatio.lean](Hilbert21/MinorRatio.lean) | 51 | 5 | 6 | 小行列式比の変換、非消滅、因数分解 |
| 13 | [ThreeCharts.lean](Hilbert21/ThreeCharts.lean) | 319 | 10 | 19 | 大域スカラーと3点の局所データ |
| 14 | [Obstruction.lean](Hilbert21/Obstruction.lean) | 170 | 8 | 9 | `NoRealization` と全称命題の否定 |
| | **合計** | **4,295** | **434** | **516** | 空行・コメント込み |

上表に集約ファイル `Hilbert21.lean` の16行を加えると、Lean ソース全体で4,311行です。

## 検証記録

2026年12月27日、Linux x86_64。Lean と Mathlib はどちらも `v4.37.0` です。[audit_log.txt](audit_log.txt) に各追加時の最終成功ログ、ソースのハッシュ、検査結果を収録しています。

| 検査 | 実測結果 |
|---|---|
| `lake build` | プロジェクトの再構築に120.49秒、エラー0、警告0 |
| 仕様と依存 | 01・02 の SHA-256 一致、14本の直接依存一致、外部クライアント16例が成功 |
| 公理の確認 | `#print axioms` を明示的宣言516件すべてで実行。生成分を含むカーネル定数812件にも `Lean.collectAxioms` を実行 |
| 依存公理の和集合 | `propext`、`Classical.choice`、`Quot.sound` のみ。クライアントと公理検査で189.95秒 |
| `leanchecker` | 全14モジュールの再検査に成功。個別プロセスの合計336.54秒 |
| 禁止語 | 配布25ファイルで指定5語の完全一致が0件 |

最終監査は ZIP からソースを新しいディレクトリに展開し、プロジェクト自身のビルド済みファイルがない状態で実施しました。GitHub への直接の依存取得で TLS 証明書エラーが生じたため、検証環境では同版のソースと依存キャッシュを Lake のローカル設定で参照しました。初回ダウンロードや Mathlib 全体の再構築に要する時間は含みません。

- Lean のコミットは `8ace68f13a4e75a6379035dc8cb6366221ca8c1d` です。
- [Mathlib の固定リビジョン](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) と8個の間接依存を `lake-manifest.json` に固定しています。配布物にはローカルパス設定やビルド済みファイルを含めません。
- `leanchecker` は各モジュールの import 済み環境に新規宣言を再投入しています。依存先の全宣言の再検証は対象外です。

## 再検証

Linux 上で Elan、Python 3.11 以上、bubblewrap を用意し、新規に取得したリポジトリで実行します。
[Challenge.lean](Challenge.lean) は [Problem.lean](Hilbert21/Problem.lean) から必要な定義をそのまま収録し、Mathlib だけを読み込みます。
2つの定理の主張と [Solution.lean](Solution.lean) の証明は別々にビルドします。
[comparator.json](comparator.json) は対象定理と許可する3公理を指定し、[formalization.yaml](formalization.yaml) は形式化の範囲と出典を記録しています。

```bash
python3 scripts/check_submission.py
sha256sum --check --strict SHA256SUMS
mapfile -t mods < <(awk '/^public import Mathlib[.]/ {print $3}' Hilbert21/*.lean Challenge.lean | sort -u)
lake exe cache get "${mods[@]}"
unset COMPARATOR_BWRAP
lake comparator --json
python3 scripts/audit.py
```

[CI](.github/workflows/ci.yml) は専用の環境で標準 Linux サンドボックスを使って Comparator を実行します。
証明検査では `lake --wfail build` と Challenge の個別ビルドを行い、使用例と証明側の宣言の依存公理を検査します。
全17モジュールに対して個別のプロセスで `leanchecker` を実行します。両ジョブで追跡ファイルと SHA-256 を照合します。

## 出典とライセンス

- Batch 8 の `audit/H21.md` にある階数4・特異点3個の構成に準拠しています。
- [Gontsov–Poberezhnyi, 2008, Example 1, pp. 616–617](https://doi.org/10.1070/RM2008v063n04ABEH004547)
- [Apache License 2.0](LICENSE)
