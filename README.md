## My lean castle

- [My lean castle](#my-lean-castle)
  - [前言](#前言)
  - [证明经验](#证明经验)
    - [1. 整体代码结构](#1-整体代码结构)
    - [2. 证明代码的编写](#2-证明代码的编写)
      - [2.1 题目的严谨数学语言证明](#21-题目的严谨数学语言证明)
      - [2.2 题目的形式化](#22-题目的形式化)
      - [2.3 证明框架的搭建](#23-证明框架的搭建)
      - [2.4 各个部分的具体完善](#24-各个部分的具体完善)
    - [3. 经验总结](#3-经验总结)
    - [4. 题目](#4-题目)
      - [2025/06/21](#20250621)

下面的文字是我在2025年6月份所写，仅为本人为了完成项目临时抱佛脚进行的lean4学习，见解浅薄，如需深入了解形式化领域还请前往[mathlib相关社区](https://mathlib.org/)、[lean4相关社区](https://www.leanprover.cn/)阅读文档学习，或者利用AI学习（当时的AI对于这方面的造诣极浅，导致当时做这个东西非常痛苦，这也是我写下这个小文章的原因，虽然烂尾了哈哈。）。同时该仓库中所使用的mathlib版本已过时，在新版本下势必会有很多报错。但是目前我已不太想要继续学习这个领域的东西和进行形式化了（尽管能力也不是很强），谨建立这个仓库作为往日题目的记录吧，后续可能不会再更新这个仓库了。同时由于有部分代码库是团队共同完成，该仓库不会进行公开，仅仅放置一些简单题目或者个人完成的题目。

具体的题目内容在New1目录中。剩余的是一些配置文件如可以在lean-toolchain中找到lean的版本信息，在lakefile.toml中找到mathlib的版本信息。

202507中的大部分原代码均来自网络已有代码框架或代码，仅仅是根据mathlib版本进行的微调，并非所有均由我本人所写，算是一个汇总。



### 前言

初次了解到lean这个语言是在qq朋友的推荐下，让我跟着某个公司的员工一起去做形式化的题目。那人在qq空间打着时薪200的消息招人，我朋友于是就想到了我，让我去当黑奴赚赚钱。于是我加了那人的好友，并说我想跟着做，问需要什么要求。他说，至少应该有cmc省二的竞赛经历。好家伙我一个普普通通的高考生哪来这么逆天的奖项，我说我没有。他给我发了三道样题，说看看能不能做出来。两道题比较简单，剩下一道是明明显显的数论题目，而我最弱的就是这种题目了，甚至当时我连同余符号都还不太懂，比如`a|b`是b整除a还是a整除b都还不是多明确。

但是我会灵活使用gpt和deepseek辅助我来完成。同时看到了他给的提示，那道题需要用到升幂定理（Lift the Exponent）；配合上gpt的数学证明，我也算是手写出了证明过程并发给他，证明自己有能力完成任务。他也便接受了，给了我lean安装和mathlib等等的配置教程，推荐去做一下自然数游戏：[Lean:Nature Number Game](https://adam.math.hhu.de/#/g/leanprover-community/nng4)。接下来几天就尝试做了一下这个小游戏，感觉lean的代码形式与python或者cpp都不太一样。不过都是逐行执行的，这没问题。可能在后续的深入学习后我会了解一下这个语言的实现具体方式吧。

接着他便直接给我发了一个大型文件，我记得那个命题他的框架写了10多个have，每一个的证明过程都巨长无比，其中他留了一些sorry让我填。我：？？？有一种连python语法还没学完就让做洛谷紫题的美感了。我硬着头皮打开文件，看着一堆根本看不懂的代码，和右边根本看不懂的证明目标，在**gpt和deepseek**的帮助下勉勉强强给屎山给堆出来了。

不过我觉得当前的问题是，网络上的lean**系统的教程**比较少，没有类似于热门编程语言如python或cpp的各类丰富学习资源和练习平台与题目。而ai在该领域的数据又极少，导致学习起来极其困难。我是在他发的很多让我填sorry的文件中学习的一些基本的编写方式和常见的策略。如下罗列自己目前为止学习到的证明经验。

### 证明经验

#### 1. 整体代码结构

首先开头`import Mathlib`是足够的。接着是将要证明的命题题目写出来，放到`theorem`里面，如：

```lean
import Mathlib
/-
Theorem: For any natural number N, the sum of four consecutive Fibonacci numbers
starting from fib(N) is not itself a Fibonacci number.
-/
theorem sum_not_fib {N : ℕ}
  (fib: ℕ → ℕ)
  (hfib0: fib 0 = 0)
  (hfib1: fib 1 = 1)
  (hfib_rec: ∀ n, fib (n + 2) = fib n + fib (n + 1)):
    ¬∃ n, fib n = fib N + fib (N + 1) + fib (N + 2) + fib (N + 3) := by sorry
```

题目意思是证明对于任意连续的四个斐波那契数，它们的和不是斐波那契数。可以看到theorem的结构是：
```lean
theorem 命题的名字 (变量名/假设名 : 类型/假设) : 待证明的问题 := by 证明具体过程
```
其中sorry表示该处待证明，可以在打框架时使用，保证整体是可以运行的，然后后续进行逐个sorry的填写。

此外，Mathlib中有一些已有的Theorem在证明中可以直接用，但是某些可能不完善，需要自行补充引理，可以在主theorem之前写若干`lemma`作为辅助引理。lemma的结构与theorem是一样的。如果是一些较小型的引理，可以直接在主theorem里面写成`have`，结构同上。于是整体的代码框架将会是：前面若干个lemma、中间一个完整的大theorem，内部许多个have。在编译器中，如果一个lemma或者theorem证明完成，会在theorem定义的首行左侧显示蓝色的双对号；如果证明过程中留有sorry且可运行则会显示黄色的三角叹号标志；否则不会有标志，说明内部可能有证明出错的部分待修改。

[图1：蓝色双对号表示证明完成]

[图2：黄色三角叹号表示留有sorry]

#### 2. 证明代码的编写

##### 2.1 题目的严谨数学语言证明

该处可借助强大的ai完成。

##### 2.2 题目的形式化

该处可利用网站https://demo.projectnumina.ai 来完成；或者自己手写。

##### 2.3 证明框架的搭建

参考1中的整体代码框架，按照2.1中的数学证明进行分解搭建。

##### 2.4 各个部分的具体完善

在2.3中留有大量的sorry，此时可以逐个填写。

#### 3. 经验总结

烂尾了。。。


#### 4. 题目

##### 2025/06/21

**Problem 1:**

题目：

已知数列$ \{a_n\} $满足： $ a_1=1,a_{n+1}=\dfrac{1+a_n}{1-3a_n} (n \in \N+)$，求 $ a_{2025} $的值。

证明：利用以3为周期的性质，从第一项开始取值以1，-1，0循环。

形式化思路：

1. 命题中要以证明的形式表示，所以要先计算得出$ a_{2025} $的值为0。
2. 计算前4项的值，把1，-1，0的结果在前面几项利用通项公式算出来。
3. 证明所有的$ a_n $的取值都在{1,-1,0}之中。
4. 证明通项公式中分母非0，保证合法性。
5. 证明周期性，即$ a_{n+3}=a_n $。
6. 利用周期性证明3的倍数项均等于 $ a_3 $,即$ a_{3*k}=a_3 $。
7. 证明$ 2025=3 \cdot 675 $，利用第六步结果得证。
   

证明细节：


①theorem写为：

```lean
theorem value_of_a_2025
    (a : ℕ → ℝ)
    (ha1 : a 1 = 1)
    (han : ∀ n, 0 < n → a (n + 1) = (1 + a n) / (1 - 3 * a n)) :
    a 2025 = 0 := by sorry
```

类似于斐波那契的定义方式，写出函数名、已知的首项、通项公式三部分。

②在第3步中，采用`have h_val : ∀ n, 1 ≤ n → a n ∈ ({1, -1, 0} : Set ℝ) := by`的写法，那么第一步就是`intro n hn`。目标为：

> n : ℕ
>
> hn : 1 ≤ n
>
> ⊢ a n ∈ {1, -1, 0}

采用**对n的归纳法**，即：`induction' n with n ih`，接下来使用·来开头分别证明n取zero和succ时成立。在succ中，已知`ih : 1 ≤ n → a n ∈ {1, -1, 0}`，求证`⊢ a (n + 1) ∈ {1, -1, 0}`，问题是此时有限制`hn : 1 ≤ n + 1`，导致无法说明n是严格大于0的，也就是无法直接对a (n+1)展开，所以再对n进行归纳：`cases' n with n`。在展开后，只需要借助第二步中的三个值分别证明即可。

③在第5步中，同样采用类似第三步的写法：`have h_period : ∀ n ≥ 1, a (n + 3) = a n := by`，第一步`intro n hn`，接下来对n使用**强数学归纳法**：`induction' n using Nat.strong_induction_on with n ih`，即假设对于0到n之间的m，命题均成立，即`ih : ∀ m < n, m ≥ 1 → a (m + 3) = a m`，借用这些成立的来证明取到n值时也成立，即`⊢ a (n + 3) = a n`。

④在第6步中，有

> ih : k + 1 ≥ 1 → a (3 * (k + 1)) = a 3
> ⊢ a (3 * (k + 1)) = a 3

发现目标就是ih的右侧，此时使用`apply ih`即可把目标转为证明`k + 1 >= 1`。这是apply的一个用处。

**Problem 2:**

题目：

Given an arithmetic sequence $ {a_n} $  and integer $m ≥ 3$ satisfying:
First term $a₁ = 1$, m-th term $aₘ = 2$, and 
$$
\sum_{k=1}^{m-1} \dfrac{1}{a_k \cdot a_{k+1}} = 3
$$

Find the sum $S = a₁ + a₂ + ... + aₘ$.

证明：利用等差数列数列性质和已知等式计算出公差d和m的值。

形式化思路：

1. 命题同样要以证明的形式写，首先要计算得出答案是21 / 2，类型为$\R$，同时对于等差数列，可以定义一个函数a，其从自然数$\N$映射到实数$\R$，然后就可以采用三步走在theorem里面定义函数：
   1. 函数名和映射类型关系：`(a : ℕ → ℝ)`
   2. 已知首项和其他项：`(ha1 : a 1 = 1) (ham : a m = 2)`
   3. 递推公式：`(hd : ∃ d, ∀ n ≥ 1, a (n + 1) = a n + d)`
2. 命题中求和采用的是`Finset.Icc 1 m`，定义是`The finset $[a, b]$ of elements x such that a ≤ x and x ≤ b. Basically Set.Icc a b as a finset.`，即左闭右闭。
   
   在证明中还有`Finset.Ico`，定义是`The finset $[a, b)$ of elements x such that a ≤ x and x < b. Basically Set.Ico a b as a finset.`，即左闭右开；

   以及`Finset.range`，定义是`range n is the set of natural numbers less than n`，和python中的range是一样的意思。

3. 命题是等差数列递推，需要一个have证明通项公式：`have han : ∀ n ≥ 1, a n = 1 + (n - 1) * d := by`。证明使用了对n的**归纳法**，且不是普通的从0开始的induction而是约定一个base，和大于base的两种情形，这里采用的是`induction n,hn using Nat.le_induction with`的写法。此前的have赢写为任意命题，同时第一步要`intro n hn`；此后写为
   ```lean
   | base => sorry
   | succ k hk ih => sorry
   ```
   来完成证明。

4. 这里有很典型的一些数学证明，如hdpos证明d不等于0，和hdpos'证明d严格大于0。在两个命题中均用到了反证法：`by_contra not`，然后一般而言会对not进行`push_neg`，得到正向命题。
5. 证明很经典的裂项等式(term_eq)：

   \dfrac{1}{a_i \cdot a_{i+1}} = \dfrac{1}{d} \cdot (\dfrac{1}{a_i} - \dfrac{1}{a_{i+1}}), i \in [1,m)
   $$

   首先命题为了表示i的范围，写了一个任意命题和一个连续的蕴涵式。由于$\rightarrow$是右结合的，所以` 1 ≤ i → i < m → 1 / (a i * a (i + 1)) = (1 / d) * (1 / a i - 1 / a (i + 1))`这种写法实际上和` 1 ≤ i ∧ i < m → 1 / (a i * a (i + 1)) = (1 / d) * (1 / a i - 1 / a (i + 1))`这种写法是一致的。当然，写成任意和蕴涵之后的第一步是intro；由于分母有函数映射要先证明均不为0（在后续的calc运算中有除以这两项的步骤）；在calc中，由于出现了除法的相关运算，可以使用**field_simp**来自动化处理一些计算，如在第二步中，创造出了一个`1/d`，需要使用hdpos来说明d不为0，就可以使用`by field_simp [hdpos]`完成证明。

6. 有了列项的这一个等式之后，可以进行累加的全部列项和化简了(sum_eq)。
   1. 在第一步中使用Finset.sum_congr，将累加左侧的每一项都使用term_eq化简。代码为`rw [Finset.sum_congr (by exact rfl) (fun i hi => term_eq i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)]`。其中，第一个rfl是证明索引集不变，第二个是匿名函数。
    > Deepseek：
    > 1. rfl：
    > 表示索引集合 Finset.Ico 1 m 自身不变（即 s = t 的证明）。相当于 `r : Finset.Ico 1 m = Finset.Ico 1 m` 的简写。
    > 2. 匿名函数 fun i hi => ...：
    >这是第二个参数 h，用于替换求和项。
    >对每个 `i ∈ Finset.Ico 1 m`（hi 是 i ∈ Finset.Ico 1 m 的证明），将 `1 / (a i * a (i + 1))` 替换为 `term_eq` 给出的形式。
    >3. term_eq 的调用：
    >`term_eq i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2` 展开为：
    >`i`：当前求和的索引。
    >`(Finset.mem_Ico.1 hi).1`：从 hi : i ∈ Finset.Ico 1 m 中提取 1 ≤ i。
    >`(Finset.mem_Ico.1 hi).2`：从 hi 中提取 i < m。
    >这些参数传递给 term_eq，证明当前项等于裂项形式。
   2. 接下来就是相邻两项的相同项化简了。在此处会用到telescope_lemma的证明，同样用到了对range n中的n的**归纳法**。此外在写这个lemma的时候保证是大减小，需要关注一下单调性。同时，在涉及求和时往往range比较方便，所以会用到Ico转为range的操作。
   3. 如果想在求和符号展开某个函数或者一个通项公式，采用simp_rw。

7. 接着就可以借助题目条件把d和m的值都解出来，这里面采用field_simp会很方便，apply_fun也是很好的方法。
8. 最后求出题目要求的式子即可，同样从range入手，并转到Icc。

代码：
```lean
import Mathlib

/-
Given an arithmetic sequence {a_n} and integer m ≥ 3 satisfying:
First term a₁ = 1, m-th term aₘ = 2, and Sum from k=1 to m-1 of 1/(aₖ·aₖ₊₁) = 3
Find the sum S = a₁ + a₂ + ... + aₘ.
-/

theorem arithmetic_series_sum
    (m : ℕ) (hm : m ≥ 3)
    (a : ℕ → ℝ)
    (ha1 : a 1 = 1)
    (ham : a m = 2)
    (hd : ∃ d, ∀ n ≥ 1, a (n + 1) = a n + d)  -- The definition of the arithmetic sequence
    (hsum : ∑ i ∈ Finset.Icc 1 (m - 1), 1 / (a i * a (i + 1)) = 3) :
    ∑ i ∈ Finset.Icc 1 m, a i = 21 / 2 := by

  -- Obtain tolerance d
  rcases hd with ⟨d, hd⟩

  -- Proof of the General Term Formula (n≥1)
  have han : ∀ n ≥ 1, a n = 1 + (n - 1) * d := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => -- n = 1
      rw [ha1]
      simp
    | succ k hk ih => -- n > 1
      have hk1 : 1 ≤ k := by linarith
      rw [hd k hk1, ih]
      rw [add_assoc]
      simp -- get (↑k - 1) * d + d = ↑k * d
      ring

  -- Calculate the relationship between the number of a_1 and a_m terms
  have hm1 : 1 ≤ m - 1 := by omega
  have key_eq : 1 + (m - 1) * d = 2 := by
    rw [← ham, han m (by linarith)]

  -- Prove that d is not 0
  have hdpos: d ≠ 0:=by
    by_contra d0
    simp [d0] at key_eq

  -- Proof d is strictly greater than 0
  have hdpos':d > 0:=by
    by_contra dneg
    push_neg at dneg
    have dneg':d<0:=by exact lt_of_le_of_ne dneg hdpos
    have t1: 0<(m-1:ℝ):=by
      have m1:(2:ℕ)≤(m:ℕ):=by omega
      have m2:(1:ℝ)<(m:ℝ):=by simp;exact m1
      have m3:(0:ℝ)<(m-1:ℝ):=by exact sub_pos.mpr m2
      exact m3
    have t2: (m-1:ℝ)*d<0:=by exact mul_neg_of_pos_of_neg t1 dneg'
    have t3:1+(m-1:ℝ)*d<1:=by exact add_lt_iff_neg_left.mpr t2
    linarith
  
  -- Prove that ∀ i ≥ 1: a i > 0
  have haipos : ∀ i, i ≥ 1 → a i > 0 := by
    intro i hi
    rw [han i hi]
    have t1: (i - 1 : ℝ) ≥ 0:=by norm_cast;omega
    have t2: (i - 1 : ℝ) * d ≥ 0:=by exact (mul_nonneg_iff_of_pos_right hdpos').mpr t1
    linarith
  
  have haine0 : ∀ i, i ≥ 1 → a i ≠ 0 := by exact fun i a_1 ↦ Ne.symm (ne_of_lt (haipos i a_1))

  -- Apply split-term elimination method
  have term_eq : ∀ i, 1 ≤ i → i < m → 1 / (a i * a (i + 1)) = (1 / d) * (1 / a i - 1 / a (i + 1)) := by
    intro i hi hi_m

    have step : a (i + 1) = a i + d := hd i hi

    -- Step-by-step calculation
    calc
      1 / (a i * a (i + 1))
        = 1 / (a i * (a i + d)) := by rw [step]
      _ = (1/d) * (d / (a i * (a i + d))) := by field_simp [hdpos]
      _ = (1/d) * ( (a i + d) - a i) / (a i * (a i + d)) := by ring
      _ = (1/d) * ( (a (i + 1) - a i) / (a i * a (i + 1))) := by rw [← step]; field_simp
      _ = (1/d) * (1/a i - 1/a (i + 1)) := by
        rw [sub_div]
        field_simp [haine0 i, haine0 (i + 1)]


  -- Calculate sums (i=1 to m-1)
  have sum_eq : ∑ i ∈ Finset.Ico 1 m, 1 / (a i * a (i + 1)) = (1 / d) * (1 / a 1 - 1 / a m) := by
    -- Convert to Telescoping Sum
    rw [Finset.sum_congr (by exact rfl) (fun i hi => term_eq i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)]
    
    -- Prove that ∑(1/a_i - 1/a_{i+1}) = 1/a_1 - 1/a_m
    have telescope : ∑ i ∈ Finset.Ico 1 m, (1 / a i - 1 / a (i + 1)) = 1 / a 1 - 1 / a m := by
      let f : ℕ → ℝ := fun j => 1 / a (j + 1) -- Reindex: i = j + 1
      have : ∑ i ∈ Finset.Ico 1 m, (1 / a i - 1 / a (i + 1)) = ∑ j ∈ Finset.range (m - 1), (f j - f (j + 1)) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp_rw [f]
        congr with j
        ring_nf
      rw [this]
      -- Lemma: classic telescope sum
      have telescope_lemma : ∀ n, ∑ j ∈ Finset.range n, (f j - f (j + 1)) = f 0 - f n := by -- f j - f (j + 1) > 0
        intro n
        induction' n with n ih
        · simp [Finset.sum_range_zero]
        · rw [Finset.sum_range_succ, ih]
          ring
      -- Apply the lemma and simplify
      rw [telescope_lemma (m - 1)]
      simp [f]
      have : m - 1 + 1 = m := by omega
      rw [this]
    
    -- Apply the telescope sum
    rw [← telescope]
    exact Eq.symm (Finset.mul_sum (Finset.Ico 1 m) (fun i ↦ 1 / a i - 1 / a (i + 1)) (1 / d))

  -- Transfer Finset.Ico to Finset.Icc
  have sum_eq' :  ∑ i ∈ Finset.Icc 1 (m - 1), 1 / (a i * a (i + 1)) = 1 / d * (1 / a 1 - 1 / a m) := by exact sum_eq
  -- Simplify hsum and get the equation about d
  rw [sum_eq', ha1, ham] at hsum
  field_simp at hsum
  norm_num at hsum
  apply_fun (· / 6) at hsum
  rw [← mul_assoc, mul_right_comm] at hsum
  norm_num at hsum

  -- Precisely calculate the value of d and m
  have d_val : d = 1/6 := by exact id (Eq.symm hsum)
  have m_val : m = 7 := by
    rw [d_val] at key_eq
    -- Both sides of the equation are subtracted by 1 at the same time
    apply_fun (· - 1) at key_eq
    -- Simplify
    field_simp at key_eq
    norm_num at key_eq
    -- Both sides of the equation are added by 1 at the same time
    apply_fun (· + 1) at key_eq
    -- Simplify
    field_simp at key_eq
    norm_num at key_eq
    norm_cast at key_eq

  -- Calculate the sum from a₁ to a₇
  rw [m_val]
  -- For convenience, first calculate the form of Finset.range
  have sum_formula : ∑ i ∈ Finset.range 7, a (i + 1) = 7 * (a 1 + a 7) / 2 := by
    simp_rw [fun i => han (i + 1) (Nat.succ_pos i), d_val]
    norm_num
  -- Then transfer to Finset.Ico
  have sum_formula': ∑ i ∈ Finset.Ico 1 8, a i = 7 * (a 1 + a 7) / 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp
    exact sum_formula
  -- Finally to Finset.Icc
  have sum_formula'':∑ i ∈ Finset.Icc 1 7, a i = 7 * (a 1 + a 7) / 2 := by exact sum_formula
  rw [sum_formula'', ha1]
  -- Finish the proof
  have : a 7 = 2:=by rw [m_val] at ham; exact ham
  rw [this]
  norm_num

```