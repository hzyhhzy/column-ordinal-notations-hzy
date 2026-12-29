import Bound.Scan

namespace BLBMS.PR

def oEquiv : Ordinary ≃ Graph × ℕ × ℕ × ℕ × ℕ where
  toFun y := (y.a,y.v,y.t,y.r,y.q)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance oCode : Primcodable Ordinary := Primcodable.ofEquiv _ oEquiv

theorem oFields : Primrec oEquiv := Primrec.of_equiv
theorem oBuild : Primrec oEquiv.symm := Primrec.of_equiv_symm
theorem o_a : Primrec Ordinary.a :=
  Primrec.fst.comp (oFields)
theorem o_v : Primrec Ordinary.v :=
  Primrec.fst.comp (Primrec.snd.comp (oFields))
theorem o_t : Primrec Ordinary.t :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (oFields)))
theorem o_r : Primrec Ordinary.r :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (oFields))))
theorem o_q : Primrec Ordinary.q :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (oFields))))

def sEquiv : Special ≃ Graph × ℕ × ℕ where
  toFun y := (y.a,y.e,y.v)
  invFun x := ⟨x.1,x.2.1,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance sCode : Primcodable Special := Primcodable.ofEquiv _ sEquiv

theorem sFields : Primrec sEquiv := Primrec.of_equiv
theorem sBuild : Primrec sEquiv.symm := Primrec.of_equiv_symm
theorem s_a : Primrec Special.a :=
  Primrec.fst.comp (sFields)
theorem s_e : Primrec Special.e :=
  Primrec.fst.comp (Primrec.snd.comp (sFields))
theorem s_v : Primrec Special.v :=
  Primrec.snd.comp (Primrec.snd.comp (sFields))

def fEquiv : Fill ≃ Graph × ℕ × ℕ × ℕ × ℕ where
  toFun y := (y.a,y.i,y.t,y.r,y.d)
  invFun x := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance fCode : Primcodable Fill := Primcodable.ofEquiv _ fEquiv

theorem fFields : Primrec fEquiv := Primrec.of_equiv
theorem fBuild : Primrec fEquiv.symm := Primrec.of_equiv_symm
theorem f_a : Primrec Fill.a :=
  Primrec.fst.comp (fFields)
theorem f_i : Primrec Fill.i :=
  Primrec.fst.comp (Primrec.snd.comp (fFields))
theorem f_t : Primrec Fill.t :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (fFields)))
theorem f_r : Primrec Fill.r :=
  Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (fFields))))
theorem f_d : Primrec Fill.d :=
  Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (fFields))))

end BLBMS.PR
