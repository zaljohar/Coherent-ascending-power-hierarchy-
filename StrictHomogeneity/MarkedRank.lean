import StrictHomogeneity.MarkedInterpretation
namespace StrictHomogeneity.Marked.Rank
open FirstOrder Language
abbrev A (n : ℕ) := Atom Empty n
abbrev F (n : ℕ) := Fml Empty n
def wk (a : A n) : A (n+1) := a.rename Fin.castSucc

def last : A (n+1) := .var (Fin.last n)

def disj (p q : F n) : F n := .imp p.neg q

def ball (a : A n) (p : F (n+1)) : F n := .all (.imp (.mem last (wk a)) p)

def bex (a : A n) (p : F (n+1)) : F n := .ex (.conj (.mem last (wk a)) p)

def subF (a b : A n) : F n := ball a (.mem last (wk b))

def transF (a : A n) : F n := ball a (subF last (wk a))

def ordinalF (a : A n) : F n :=
  .conj (transF a) (.conj (ball a (transF last))
    (ball a (ball (wk a) (disj (.equal (wk last) last)
      (disj (.mem (wk last) last) (.mem last (wk last)))))))

def pairF (a b c : A n) : F n :=
  .all (.iff' (.mem last (wk c)) (disj (.equal last (wk a)) (.equal last (wk b))))

def orderedF (a b c : A n) : F n := .ex (.ex
  (.conj (pairF (wk (wk a)) (wk (wk a)) (wk last))
    (.conj (pairF (wk (wk a)) (wk (wk b)) last)
      (pairF (wk last) last (wk (wk c))))))

def edgeF (f i v : A n) : F n :=
  .ex (.conj (orderedF (wk i) (wk v) last) (.mem last (wk f)))

def graphF (f I : A n) : F n :=
  .conj
    (ball f (bex (wk I) (.ex (orderedF (wk last) last (wk (wk last))))))
    (ball I (.ex (.all (.iff'
      (edgeF (wk (wk (wk f))) (wk (wk last)) last) (.equal last (wk last))))))

def nextF (f i v : A n) : F n := .all (.iff' (.mem last (wk v))
  (bex (wk i) (.ex (.conj
    (edgeF (wk (wk (wk f))) (wk last) last)
    (subF (wk (wk last)) last)))))

def historyF (f I : A n) : F n := .conj (ordinalF I) (.conj (graphF f I)
  (ball I (.all (.imp (edgeF (wk (wk f)) (wk last) last)
    (nextF (wk (wk f)) (wk last) last)))))

def levelF (α V : A n) : F n := .ex (.ex (.conj
  (.mem (wk (wk α)) (wk last))
  (.conj (historyF last (wk last)) (edgeF last (wk (wk α)) (wk (wk V))))))

def rankCmp : F 2 := .ex (.ex (.conj
  (levelF (.var 2) (.var 3))
  (.conj (.mem (.var 0) (.var 3)) (.neg (.mem (.var 1) (.var 3))))))

/-- Ordinary cumulative-rank comparison: there is a hierarchy level
which contains x but does not contain y. The general theorem is uniform
in the comparison formula; this is its usual ZF rank instance. -/
def BoffaZF := ExactFO.Source.BoffaZF rankCmp

theorem final (h : BoffaZF.IsSatisfiable) :
    Marked.Exact.Theory.IsSatisfiable ∧ WeakBoffa.NFTheory.IsSatisfiable :=
  Marked.Exact.boffa_to_marked_and_NF rankCmp h
end StrictHomogeneity.Marked.Rank
#print axioms StrictHomogeneity.Marked.Rank.final
