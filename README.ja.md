# 床関数列が線形漸化式を満たす部分列をもつ条件

[English](README.md) · [SpecialNumbers.pdf](output/pdf/SpecialNumbers.pdf) · [SHORT.md](SHORT.md) · [Answer.lean](SpecialNumbers/Answer.lean) · [VERIFY.md](VERIFY.md) · [SOURCES.md](SOURCES.md)

[Clark Kimberling の第23問「Special Numbers」](https://faculty.evansville.edu/ck6/integer/unsolved.html) は、数列 $\lfloor mr\rfloor$（$`m=1,2,\ldots`$）が、定数係数の斉次線形漸化式を満たす無限部分列をもつような実数 $r$ の特徴づけを求めています。この条件を満たす数の集合を $S$ とします。添字は正の整数で狭義単調増加とし、漸化式を課す対象は部分列の値です。

## 答え

$|r|$ の整数部と小数点以下 $n$ 桁までの2進表示から、下記の整数 $J_n$ を計算します。2通りの2進表示をもつ数には末尾が0になる方を使います。$`J_n`$ は単調非減少で、次が成り立ちます。

```math
r\in S\quad\Longleftrightarrow\quad
\exists N\ \forall n\ge N,\quad J_n=J_N.
```

各段階は入力の桁数に関して多項式時間で計算できます。$`|r|\gt1`$ の範囲では、有限桁で計算を打ち切って一般に所属を決めることはできません。同じ符号と同じ有限桁の続きを選んで、$`S`$ に入るリウヴィル数も、入らないリウヴィル数も作れます。

### 整数の計算

所属だけを判定するなら $c=0$ とします。元の符号で添字も復元する場合は、$`r\lt0`$ のときに限って $c=1$ とします。

```math
z=\lfloor 2^n|r|\rfloor,\qquad L=z/2^n,\qquad U=(z+1)/2^n.
```

正整数 $q$ を使える条件は、$`L\le1`$ であるか、次の不等式が成り立つことです。

```math
\max\left(1,\left\lceil\frac{q-c}{U}\right\rceil\right)
\le
\min\left(q,\left\lfloor\frac{q+1-c}{L}\right\rfloor\right).
```

$j=1,\ldots,n$ を小さい順に試します。

1. $j$ の2進表示で1が立つ位置を、小さい順に並べます。一の位を1番目とします。位置の個数が正の偶数 $2d$ のとき、その列を $w_0,\ldots,w_{2d-1}$ とします。
2. 行列 $`G=(w_{i+k})_{0\le i,k\lt d}`$ が正則なら、$`Ga=(w_{i+d})_{0\le i\lt d}`$ を有理数上で解きます。
3. $i=d,\ldots,d+n-1$ の順に $w_{i+d}=\sum_{k\lt d}a_k w_{i+k}$ で $n$ 項を付け加えます。全 $2d+n$ 項が使える正整数で、狭義単調増加であることを確かめます。

すべてを通過する最初の $j$ が $J_n$ です。一つも通らなければ $J_n=n+1$ とします。

## 証明

まず符号に合わせた $c$ を使います。$`q`$ の条件は、$`L\le1`$ またはある整数 $1\le m\le q$ について $q\le mU+c$ かつ $mL+c\le q+1$ となることです。精度を上げると区間 $[L,U]$ は狭くなります。同じ $j$ が後の段階を通れば、それ以前のどの段階でも、試しさえすれば通ります。新たに試す番号は前の段階で候補がないときの値以上なので、$`J_n`$ は減少しません。

したがって、$`J_n`$ がやがて一定になることと、一つの固定した番号が全精度で条件を満たすことは同値です。実際、一定値は十分後で必ず試されて通ります。逆に全精度で通る番号は、試される前から $`J_n`$ の上界です。

$0\lt r\le1$ なら添字 $\lceil j/r\rceil$ で値 $j$ が得られます。$`-1\le r\lt0`$ なら添字 $\lfloor j/|r|\rfloor$ で値 $-j$ が得られます。ここで $j=1,2,\ldots$ です。$`r=0`$ では全項が0です。いずれの場合も、番号3から得られる $1,2,4,8,\ldots$ は全精度で検査を通ります。

以下 $s=|r|\gt1$ とします。$`L\gt1`$ がやがて成り立ち、$`m`$ の候補は有限個なので、全精度で使える $q$ には無限に多くの段階で同じ $m$ が使えます。極限を取ると次を得ます。逆は $L\le s\le U$ から従います。

```math
q\le ms+c\le q+1,\qquad 1\le m\le q,\quad m\in\mathbb Z. \tag{1}
```

**必要性。** $r\in S$ とし、該当する部分列の値の絶対値を $q_i$ とします。符号は共通で、絶対値を取っても漸化式を満たします。$`m\mapsto|\lfloor mr\rfloor|`$ は0から狭義単調増加するので、$`q_i`$ は狭義単調増加する正整数で、元の添字を使って (1) を満たします。

最小の漸化式の次数を $`d`$ とします。$`G=(q_{i+k})_{i,k\lt d}`$ が特異なら、最初の $d$ 個のシフト列の非自明な線形結合で最初の $d$ 項が0になります。この結合も同じ漸化式を満たすため全項が0です。最後の非零係数に対応する項について解けば次数を下げられます。$`q_0\gt0`$ なので次数0の関係もありません。よって $G$ は正則で、

```math
j=\sum_{i=0}^{2d-1}2^{q_i-1}
```

から係数と全項が復元され、全精度で検査を通ります。

**十分性。** 全精度で通る番号はただ一つの初期列と係数を定めます。任意の有限部分が検査を通るので、全項が狭義単調増加する正整数で (1) を満たします。$`r`$ が無理数なら (1) の両端に等号はなく、床関数の値は $r\gt0$ で $q$、$`r\lt0`$ で $-q$ です。値の絶対値が増えるため添字も増えます。有理数 $r=p/h,\ h\gt0$ では添字 $h,2h,\ldots$ が値 $p,2p,\ldots$ を与えるので、閉区間の端点でも結論は保たれます。

最後に、無理数では $\lfloor-mr\rfloor=-\lfloor mr\rfloor-1$ です。元の値を消すシフト多項式 $P(X)$ に対して $(X-1)P(X)$ が反転後の値を消します。有理数は両符号とも可能です。したがって所属だけなら $|r|$ に対して $c=0$ としてよいことが分かります。これで両方向が示せました。

## 検証と読み方

- [Answer.lean](SpecialNumbers/Answer.lean) の `kimberling23` は実数係数、[Selection.lean](SpecialNumbers/Selection.lean) の `Codes.answer` は整数係数で、どちらも正の次数を明記しています。[Recovery.lean](SpecialNumbers/Recovery.lean) では閉区間の端点を含めて実際の添字を復元します。
- [PROOF.md](PROOF.md) は有限行列による別証明です。[STRUCTURE.md](STRUCTURE.md) は添字にも漸化式を要求したときに限って、解が実代数的数全体になる理由を示します。[REDUCTION.md](REDUCTION.md) は判定の難しさを証明します。
- [GOLDEN.md](GOLDEN.md) は黄金比とその負数に対する極限値を確定します。[ORDERS.md](ORDERS.md) は共通の次数と指定公比、[LAYERS.md](LAYERS.md) は最小次数ごとの分布、[SIGNS.md](SIGNS.md) は符号反転で起きる次数の変化、[SPECTRAL.md](SPECTRAL.md) は整数行列の反復による別の特徴づけを扱います。

Python 3.10 以降では、標準ライブラリだけで次の例を試せます。最初のコマンドでは、黄金比で8桁まで通る番号5が9桁目で落ちます。二つ目は有理数の端点の例です。

```sh
python3 -m scripts.codes --phi --bits 10 --trace
python3 -m scripts.codes --rational 2 --bits 16
python3 -m unittest discover -s tests -v
```

Lean 4.36.0 と Bash 4 以降を使い、リポジトリのルートで実行します。

```sh
bash scripts/verify.sh --main
bash scripts/verify.sh --all
```

前者は主定理を、後者は付随する形式証明と計算例も含めて検査します。[VERIFY.md](VERIFY.md) に初期状態からの再現手順、Leanの検証範囲、通常の数学的証明だけを付けた結果を記載しています。

## 公開と報奨の扱い

数学的議論、Leanの形式証明、プログラム、本文は OpenAI Codex が作成しました。外部査読や主催者の判定は受けていません。報奨は解答者名義による OEIS への50米ドルの寄付です。GitHubでの公開だけでは受賞は決まりません。原典、先行研究との比較、AI利用と事前公開に関する規定は [SOURCES.md](SOURCES.md) にまとめています。
