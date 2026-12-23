# Average-case quantum circuit lower bounds for APP

[Paper](quantum-circuit-lower-bounds.pdf) · [LaTeX source](quantum-circuit-lower-bounds.tex) · [Focused paper and notes (ZIP)](quantum-circuit-lower-bounds-focused.zip)

Fix positive integers $k,d$. Given a language $L$, we shall say that a length $n$ is *hard* for $L$ if for every quantum circuit $C$ with at most $n^k$ gates and every advice state $\rho$ on at most $n^k$ qubits,

$$
\left|\Pr[C(x,\rho)=L(x)]-\tfrac12\right|<n^{-d}.
$$

Here $x$ is chosen uniformly from $\{0,1\}^n$, the probability is taken also over the measurements made by $C$, and $\rho$ is the same for all inputs of length $n$.

Recall that a language belongs to $\mathsf{APP}$ if we can approximate its characteristic function to within $1/3$ by a ratio of signed counts in $[0,1]$, with a positive denominator depending only on the input length. A signed count is the difference of two $`\#\mathsf P`$ functions.

## Main results

In [Theorem 1.1](quantum-circuit-lower-bounds.pdf#page=2) we obtain an integer $a\geq 2$ such that for each fixed integer $c\geq 2a$ there exists a language $L\in\mathsf{APP}$ for which, for every sufficiently large $m$, either $m$ is hard or every length in $[m^a,m^c]$ is hard. Furthermore, the set of hard lengths is robust, i.e. for each integer $b\geq 2$ it contains all the integers in $[u,u^b]$ for some integer $u\geq 2$.

The language admits a polynomial-time quantum verifier which tests a proposed advice state prior to receiving the input. In Theorem 1.1 we allow the verifier $O(\log n)$ trusted classical bits per length. In [Theorem 1.2](quantum-circuit-lower-bounds.pdf#page=2) we use the input length to specify a stage of the computation, so that one trusted bit suffices. More precisely, given a rational $0<\eta<1$, we obtain a language $L'\in\mathsf{APP}$ and an integer $c$ such that for every sufficiently large $u$ there is an interval

$$
[N,N+\lfloor N^{1-\eta}\rfloor]\subseteq [u,u^c]
$$

consisting entirely of hard lengths for $L'$. The $\mathsf{APP}$ computation in both theorems uses no advice.

## Outline of the proof

Our interest in prediction arose in studying reductions between telic problems. In such a reduction we may have to answer a query chosen on the basis of all the preceding answers. Thus even if we can answer most queries correctly we may have considerable difficulty answering the particular queries made in the course of a search.

Consider, for instance, a word $w$ specifying the times at which an orbit visits a set. For a subset $I$ of the times let $p(I)$ be the parity of the number of visits at times in $I$. Then

$$
w_i=p(I)+p(I\mathbin{\triangle}\{i\})\pmod 2.
$$

Choosing $I$ uniformly we see that each of the two sets on the right is uniformly distributed. Consequently, a procedure computing the parity with probability of error at most $\epsilon$ on a random subset gives one determining whether a visit occurs at a prescribed time with probability of error at most $2\epsilon$ ([Section 1.2](quantum-circuit-lower-bounds.pdf#page=2)). This estimate is insufficient when $\epsilon$ is close to $1/2$.

In the [proof of the circuit lower bound](quantum-circuit-lower-bounds.pdf#page=3) we consider a computation consisting of $t+1$ stages. If we choose the stage uniformly we can predict a bit with advantage $1/(2(t+1))$ simply by computing the first stage and guessing at all the others. We therefore interpolate the tables of values through stage $t$ into a single polynomial $P_t$. By [Theorem 6.2](quantum-circuit-lower-bounds.pdf#page=17), an inverse polynomial advantage in predicting a random parity of the bits of $P_t$ at a random point allows us, with additional advice, to evaluate $P_t$ at any prescribed point. Three evaluations suffice to evaluate $P_{t+1}$ ([Proposition 4.1](quantum-circuit-lower-bounds.pdf#page=9)).

At each stage we make a counting comparison independently of the input, so that the denominator in the approximation is common to all inputs of a given length (Lemmas [5.5](quantum-circuit-lower-bounds.pdf#page=13) and [5.6](quantum-circuit-lower-bounds.pdf#page=14)). Suppose the comparison fails for the first time at stage $t+1$. The comparison at stage $t$ gives the required approximation, whereas a predictor with the prescribed advantage at stage $t$ would imply that the comparison at stage $t+1$ succeeds ([Lemma 7.1 and the proof of Theorem 1.1](quantum-circuit-lower-bounds.pdf#page=19)).

In [Section 10](quantum-circuit-lower-bounds.pdf#page=23) we construct a sequence of periodic orbits for which in the limit the marks recording the visits are independent fair bits, even conditional on the observations made by the specified quantum circuits. Upon adjoining the counting approximation to the observations, each mark is a continuous function of the resulting record.

## Focused paper and notes

In the focused edition we give the argument independently of the theory of telic problems. The theorem and equation numbers agree in the two versions. The directory `focused/` contains `app_dynamics.pdf` and its LaTeX source. In `notes/reading-a-history.md` we describe how the problem arose and give an example of the construction for a computation consisting of three stages. To follow the links from the note to the expanded paper and the general theory, extract the archive in this directory.
