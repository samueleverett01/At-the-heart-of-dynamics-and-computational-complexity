# Average-case quantum circuit lower bounds for APP

[Read the paper](quantum-circuit-lower-bounds.pdf) · [LaTeX source](quantum-circuit-lower-bounds.tex) · [Theorems 1.1 and 1.2](quantum-circuit-lower-bounds.pdf#page=2) · [Outline of the proof](quantum-circuit-lower-bounds.pdf#page=3)

Suppose we wish to predict a bit of a computation consisting of $t+1$ stages. If we choose the stage uniformly, we can obtain an advantage of $1/(2(t+1))$ simply by computing the first stage and guessing at all the others. We encode the history so that a predictor with a prescribed inverse polynomial advantage on a random bit of the encoding allows us, with additional advice, to evaluate the computation at any stage of our choosing.

## Main results

For every pair of positive integers $k,d$ we construct a language $L$ in the counting class $\mathsf{APP}$ with a robust set of hard input lengths. At each such length $n$, for every quantum circuit $C$ with at most $n^k$ gates and every advice state $\rho$ on at most $n^k$ qubits,

$$
\left|\Pr[C(x,\rho)=L(x)]-\tfrac12\right|<n^{-d},
$$

where $x$ is chosen uniformly and the advice is common to all inputs of length $n$. In Theorem 1.1 we obtain an integer $a\geq 2$ such that for every fixed integer $c\geq 2a$ we can choose $L$ so that for all sufficiently large $m$, either $m$ is hard or **every length in $[m^a,m^c]$ is hard**. Robustness means that for each integer $b\geq 2$ the set of hard lengths contains an interval $[u,u^b]$ for some integer $u\geq 2$.

The quantum verifier in Theorem 1.1 uses logarithmically many trusted classical bits per length. In Theorem 1.2 we use the input length to specify a stage of the computation, so that a single trusted bit suffices. For any fixed rational $0<\eta<1$ this gives intervals of hard lengths of the form $[N,N+\lfloor N^{1-\eta}\rfloor]$ for arbitrarily large $N$. The $\mathsf{APP}$ computations in both theorems use no advice.

## Reading the argument

Our interest in prediction arose in studying reductions between telic problems, where we have to answer each query made in the course of a search. In [§1.2](quantum-circuit-lower-bounds.pdf#page=2) we compare two ways of describing the visits of a point to a set. Given the times of the visits we can count the visits modulo two on any subset of times. Conversely, by taking singletons we recover all the times of the visits. To recover a visit at a prescribed time $i$, we can also choose a uniformly random subset and add its parity modulo two to that of the subset obtained by changing just the membership of $i$.

| Where to look | Step in the proof |
| --- | --- |
| [Proposition 4.1](quantum-circuit-lower-bounds.pdf#page=9) | We interpolate all the preceding tables into one polynomial $P_t$. Three evaluations of $P_t$ suffice to evaluate $P_{t+1}$. |
| Lemmas [5.5](quantum-circuit-lower-bounds.pdf#page=13) and [5.6](quantum-circuit-lower-bounds.pdf#page=14) | Testing a proposed evaluator before receiving the input allows us to choose a stage by counting with a common denominator for the entire input length. |
| [Theorem 6.2](quantum-circuit-lower-bounds.pdf#page=17) | A predictor for a random parity of $P_t$ gives, with additional advice, a single evaluator for $P_t$ at every point. |
| [Lemma 7.1 and the proof of Theorem 1.1](quantum-circuit-lower-bounds.pdf#page=19) | If the first failure occurs at stage $t+1$, the successful comparison at $t$ gives the counting approximation and the failure at $t+1$ rules out the predictor. |

In [§10](quantum-circuit-lower-bounds.pdf#page=23) we return to the visit problem. We obtain a sequence of periodic orbits for which the limiting marks are independent fair bits even conditional on the observations made by the specified quantum circuits. Including the counting approximation among the observations makes each mark a continuous function of the record.

## Focused paper and notes

For a treatment using the language and techniques of quantum circuit complexity and counting complexity, see the [focused paper and notes (ZIP)](quantum-circuit-lower-bounds-focused.zip). Both editions use the same theorem and equation numbers.

- `focused/` contains the original paper (`app_dynamics.pdf`) and its LaTeX source.
- `notes/reading-a-history.md` contains *What can one bit tell us about a history?*, a worked example with three stages and an account of how the question arose.

To follow the links from the note to the expanded paper and the general theory, extract the ZIP in this directory.
