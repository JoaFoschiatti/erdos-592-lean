import DesdeK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso5
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def baseL : Mundo := tomaMundo% "datos/L5.mundo"
noncomputable def columnas : Cabecera := tomaCabecera% "datos/L5.cab"
def bancosL : Nat := 17

private noncomputable def lG1 : Grupo := tomaGrupo% "datos/L5-1.serie"
private theorem lG1f0 : lG1.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG1f1 : buscar baseL lG1.b lG1.mascara lG1.t.a lG1.d.a lG1.a := by decide +kernel
private theorem lG1f2 : buscar baseL lG1.b lG1.mascara lG1.t.b lG1.d.b lG1.l := by decide +kernel
private theorem lG1f3 : buscar baseL lG1.b lG1.mascara lG1.t.c lG1.d.c lG1.c := by decide +kernel
private theorem lG1f4 : enlaza baseL lG1.t lG1.d 1 lG1.u := by decide +kernel
private theorem lG1f5 : enlaza baseL lG1.t lG1.d 2 lG1.v := by decide +kernel
private theorem lG1f6 : enlaza baseL lG1.t lG1.d 3 lG1.w := by decide +kernel
private theorem lG1f7 : exporta baseL lG1.k lG1.t lG1.p := by decide +kernel
private theorem sellolG1 : Certifica baseL lG1 :=
  ⟨lG1f0,lG1f1,lG1f2,lG1f3,lG1f4,lG1f5,lG1f6,lG1f7⟩
private theorem lS1 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG1.k lG1.p := sellolG1.ampliar (z.en (by decide +kernel))

private noncomputable def lR1_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-0.lc"
private theorem lR1_0ok : lR1_0.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_0) := locales (lS1 z) lR1_0ok

private noncomputable def lR1_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-1.lc"
private theorem lR1_1ok : lR1_1.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_1) := locales (lS1 z) lR1_1ok

private noncomputable def lR1_2 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-2.lc"
private theorem lR1_2ok : lR1_2.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_2) := locales (lS1 z) lR1_2ok

private noncomputable def lR1_3 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-3.lc"
private theorem lR1_3ok : lR1_3.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_3ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_3) := locales (lS1 z) lR1_3ok

private noncomputable def lR1_4 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-4.lc"
private theorem lR1_4ok : lR1_4.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_4ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_4) := locales (lS1 z) lR1_4ok

private noncomputable def lR1_5 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-5.lc"
private theorem lR1_5ok : lR1_5.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_5ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_5) := locales (lS1 z) lR1_5ok

private noncomputable def lR1_6 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-6.lc"
private theorem lR1_6ok : lR1_6.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_6ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_6) := locales (lS1 z) lR1_6ok

private noncomputable def lR1_7 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-7.lc"
private theorem lR1_7ok : lR1_7.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_7ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_7) := locales (lS1 z) lR1_7ok

private noncomputable def lR1_8 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-8.lc"
private theorem lR1_8ok : lR1_8.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_8ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_8) := locales (lS1 z) lR1_8ok

private noncomputable def lR1_9 : Coleccion ReglaLocal := tomaTramo% "datos/L5-1-9.lc"
private theorem lR1_9ok : lR1_9.todas (comprobarLocal columnas lG1.k lG1.p) := by decide +kernel
private theorem lR1_9ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR1_9) := locales (lS1 z) lR1_9ok

private noncomputable def lG2 : Grupo := tomaGrupo% "datos/L5-2.serie"
private theorem lG2f0 : lG2.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG2f1 : buscar baseL lG2.b lG2.mascara lG2.t.a lG2.d.a lG2.a := by decide +kernel
private theorem lG2f2 : buscar baseL lG2.b lG2.mascara lG2.t.b lG2.d.b lG2.l := by decide +kernel
private theorem lG2f3 : buscar baseL lG2.b lG2.mascara lG2.t.c lG2.d.c lG2.c := by decide +kernel
private theorem lG2f4 : enlaza baseL lG2.t lG2.d 1 lG2.u := by decide +kernel
private theorem lG2f5 : enlaza baseL lG2.t lG2.d 2 lG2.v := by decide +kernel
private theorem lG2f6 : enlaza baseL lG2.t lG2.d 3 lG2.w := by decide +kernel
private theorem lG2f7 : exporta baseL lG2.k lG2.t lG2.p := by decide +kernel
private theorem sellolG2 : Certifica baseL lG2 :=
  ⟨lG2f0,lG2f1,lG2f2,lG2f3,lG2f4,lG2f5,lG2f6,lG2f7⟩
private theorem lS2 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG2.k lG2.p := sellolG2.ampliar (z.en (by decide +kernel))

private noncomputable def lR2_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-2-0.lc"
private theorem lR2_0ok : lR2_0.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_0) := locales (lS2 z) lR2_0ok

private noncomputable def lR2_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-2-1.lc"
private theorem lR2_1ok : lR2_1.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_1) := locales (lS2 z) lR2_1ok

private noncomputable def lR2_2 : Coleccion ReglaLocal := tomaTramo% "datos/L5-2-2.lc"
private theorem lR2_2ok : lR2_2.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_2) := locales (lS2 z) lR2_2ok

private noncomputable def lR2_3 : Coleccion ReglaLocal := tomaTramo% "datos/L5-2-3.lc"
private theorem lR2_3ok : lR2_3.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_3ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_3) := locales (lS2 z) lR2_3ok

private noncomputable def lR2_4 : Coleccion ReglaLocal := tomaTramo% "datos/L5-2-4.lc"
private theorem lR2_4ok : lR2_4.todas (comprobarLocal columnas lG2.k lG2.p) := by decide +kernel
private theorem lR2_4ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR2_4) := locales (lS2 z) lR2_4ok

private noncomputable def lG3 : Grupo := tomaGrupo% "datos/L5-3.serie"
private theorem lG3f0 : lG3.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG3f1 : buscar baseL lG3.b lG3.mascara lG3.t.a lG3.d.a lG3.a := by decide +kernel
private theorem lG3f2 : buscar baseL lG3.b lG3.mascara lG3.t.b lG3.d.b lG3.l := by decide +kernel
private theorem lG3f3 : buscar baseL lG3.b lG3.mascara lG3.t.c lG3.d.c lG3.c := by decide +kernel
private theorem lG3f4 : enlaza baseL lG3.t lG3.d 1 lG3.u := by decide +kernel
private theorem lG3f5 : enlaza baseL lG3.t lG3.d 2 lG3.v := by decide +kernel
private theorem lG3f6 : enlaza baseL lG3.t lG3.d 3 lG3.w := by decide +kernel
private theorem lG3f7 : exporta baseL lG3.k lG3.t lG3.p := by decide +kernel
private theorem sellolG3 : Certifica baseL lG3 :=
  ⟨lG3f0,lG3f1,lG3f2,lG3f3,lG3f4,lG3f5,lG3f6,lG3f7⟩
private theorem lS3 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG3.k lG3.p := sellolG3.ampliar (z.en (by decide +kernel))

private noncomputable def lR3_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-3-0.lc"
private theorem lR3_0ok : lR3_0.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_0) := locales (lS3 z) lR3_0ok

private noncomputable def lR3_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-3-1.lc"
private theorem lR3_1ok : lR3_1.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_1) := locales (lS3 z) lR3_1ok

private noncomputable def lR3_2 : Coleccion ReglaLocal := tomaTramo% "datos/L5-3-2.lc"
private theorem lR3_2ok : lR3_2.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_2) := locales (lS3 z) lR3_2ok

private noncomputable def lR3_3 : Coleccion ReglaLocal := tomaTramo% "datos/L5-3-3.lc"
private theorem lR3_3ok : lR3_3.todas (comprobarLocal columnas lG3.k lG3.p) := by decide +kernel
private theorem lR3_3ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR3_3) := locales (lS3 z) lR3_3ok

private noncomputable def lG4 : Grupo := tomaGrupo% "datos/L5-4.serie"
private theorem lG4f0 : lG4.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG4f1 : buscar baseL lG4.b lG4.mascara lG4.t.a lG4.d.a lG4.a := by decide +kernel
private theorem lG4f2 : buscar baseL lG4.b lG4.mascara lG4.t.b lG4.d.b lG4.l := by decide +kernel
private theorem lG4f3 : buscar baseL lG4.b lG4.mascara lG4.t.c lG4.d.c lG4.c := by decide +kernel
private theorem lG4f4 : enlaza baseL lG4.t lG4.d 1 lG4.u := by decide +kernel
private theorem lG4f5 : enlaza baseL lG4.t lG4.d 2 lG4.v := by decide +kernel
private theorem lG4f6 : enlaza baseL lG4.t lG4.d 3 lG4.w := by decide +kernel
private theorem lG4f7 : exporta baseL lG4.k lG4.t lG4.p := by decide +kernel
private theorem sellolG4 : Certifica baseL lG4 :=
  ⟨lG4f0,lG4f1,lG4f2,lG4f3,lG4f4,lG4f5,lG4f6,lG4f7⟩
private theorem lS4 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG4.k lG4.p := sellolG4.ampliar (z.en (by decide +kernel))

private noncomputable def lR4_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-4-0.lc"
private theorem lR4_0ok : lR4_0.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_0) := locales (lS4 z) lR4_0ok

private noncomputable def lR4_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-4-1.lc"
private theorem lR4_1ok : lR4_1.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_1) := locales (lS4 z) lR4_1ok

private noncomputable def lR4_2 : Coleccion ReglaLocal := tomaTramo% "datos/L5-4-2.lc"
private theorem lR4_2ok : lR4_2.todas (comprobarLocal columnas lG4.k lG4.p) := by decide +kernel
private theorem lR4_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR4_2) := locales (lS4 z) lR4_2ok

private noncomputable def lG5 : Grupo := tomaGrupo% "datos/L5-5.serie"
private theorem lG5f0 : lG5.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG5f1 : buscar baseL lG5.b lG5.mascara lG5.t.a lG5.d.a lG5.a := by decide +kernel
private theorem lG5f2 : buscar baseL lG5.b lG5.mascara lG5.t.b lG5.d.b lG5.l := by decide +kernel
private theorem lG5f3 : buscar baseL lG5.b lG5.mascara lG5.t.c lG5.d.c lG5.c := by decide +kernel
private theorem lG5f4 : enlaza baseL lG5.t lG5.d 1 lG5.u := by decide +kernel
private theorem lG5f5 : enlaza baseL lG5.t lG5.d 2 lG5.v := by decide +kernel
private theorem lG5f6 : enlaza baseL lG5.t lG5.d 3 lG5.w := by decide +kernel
private theorem lG5f7 : exporta baseL lG5.k lG5.t lG5.p := by decide +kernel
private theorem sellolG5 : Certifica baseL lG5 :=
  ⟨lG5f0,lG5f1,lG5f2,lG5f3,lG5f4,lG5f5,lG5f6,lG5f7⟩
private theorem lS5 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG5.k lG5.p := sellolG5.ampliar (z.en (by decide +kernel))

private noncomputable def lR5_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-5-0.lc"
private theorem lR5_0ok : lR5_0.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_0) := locales (lS5 z) lR5_0ok

private noncomputable def lR5_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-5-1.lc"
private theorem lR5_1ok : lR5_1.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_1) := locales (lS5 z) lR5_1ok

private noncomputable def lR5_2 : Coleccion ReglaLocal := tomaTramo% "datos/L5-5-2.lc"
private theorem lR5_2ok : lR5_2.todas (comprobarLocal columnas lG5.k lG5.p) := by decide +kernel
private theorem lR5_2ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR5_2) := locales (lS5 z) lR5_2ok

private noncomputable def lG6 : Grupo := tomaGrupo% "datos/L5-6.serie"
private theorem lG6f0 : lG6.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG6f1 : buscar baseL lG6.b lG6.mascara lG6.t.a lG6.d.a lG6.a := by decide +kernel
private theorem lG6f2 : buscar baseL lG6.b lG6.mascara lG6.t.b lG6.d.b lG6.l := by decide +kernel
private theorem lG6f3 : buscar baseL lG6.b lG6.mascara lG6.t.c lG6.d.c lG6.c := by decide +kernel
private theorem lG6f4 : enlaza baseL lG6.t lG6.d 1 lG6.u := by decide +kernel
private theorem lG6f5 : enlaza baseL lG6.t lG6.d 2 lG6.v := by decide +kernel
private theorem lG6f6 : enlaza baseL lG6.t lG6.d 3 lG6.w := by decide +kernel
private theorem lG6f7 : exporta baseL lG6.k lG6.t lG6.p := by decide +kernel
private theorem sellolG6 : Certifica baseL lG6 :=
  ⟨lG6f0,lG6f1,lG6f2,lG6f3,lG6f4,lG6f5,lG6f6,lG6f7⟩
private theorem lS6 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG6.k lG6.p := sellolG6.ampliar (z.en (by decide +kernel))

private noncomputable def lR6_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-6-0.lc"
private theorem lR6_0ok : lR6_0.todas (comprobarLocal columnas lG6.k lG6.p) := by decide +kernel
private theorem lR6_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR6_0) := locales (lS6 z) lR6_0ok

private noncomputable def lR6_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-6-1.lc"
private theorem lR6_1ok : lR6_1.todas (comprobarLocal columnas lG6.k lG6.p) := by decide +kernel
private theorem lR6_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR6_1) := locales (lS6 z) lR6_1ok

private noncomputable def lG7 : Grupo := tomaGrupo% "datos/L5-7.serie"
private theorem lG7f0 : lG7.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG7f1 : buscar baseL lG7.b lG7.mascara lG7.t.a lG7.d.a lG7.a := by decide +kernel
private theorem lG7f2 : buscar baseL lG7.b lG7.mascara lG7.t.b lG7.d.b lG7.l := by decide +kernel
private theorem lG7f3 : buscar baseL lG7.b lG7.mascara lG7.t.c lG7.d.c lG7.c := by decide +kernel
private theorem lG7f4 : enlaza baseL lG7.t lG7.d 1 lG7.u := by decide +kernel
private theorem lG7f5 : enlaza baseL lG7.t lG7.d 2 lG7.v := by decide +kernel
private theorem lG7f6 : enlaza baseL lG7.t lG7.d 3 lG7.w := by decide +kernel
private theorem lG7f7 : exporta baseL lG7.k lG7.t lG7.p := by decide +kernel
private theorem sellolG7 : Certifica baseL lG7 :=
  ⟨lG7f0,lG7f1,lG7f2,lG7f3,lG7f4,lG7f5,lG7f6,lG7f7⟩
private theorem lS7 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG7.k lG7.p := sellolG7.ampliar (z.en (by decide +kernel))

private noncomputable def lR7_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-7-0.lc"
private theorem lR7_0ok : lR7_0.todas (comprobarLocal columnas lG7.k lG7.p) := by decide +kernel
private theorem lR7_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR7_0) := locales (lS7 z) lR7_0ok

private noncomputable def lR7_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-7-1.lc"
private theorem lR7_1ok : lR7_1.todas (comprobarLocal columnas lG7.k lG7.p) := by decide +kernel
private theorem lR7_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR7_1) := locales (lS7 z) lR7_1ok

private noncomputable def lG8 : Grupo := tomaGrupo% "datos/L5-8.serie"
private theorem lG8f0 : lG8.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG8f1 : buscar baseL lG8.b lG8.mascara lG8.t.a lG8.d.a lG8.a := by decide +kernel
private theorem lG8f2 : buscar baseL lG8.b lG8.mascara lG8.t.b lG8.d.b lG8.l := by decide +kernel
private theorem lG8f3 : buscar baseL lG8.b lG8.mascara lG8.t.c lG8.d.c lG8.c := by decide +kernel
private theorem lG8f4 : enlaza baseL lG8.t lG8.d 1 lG8.u := by decide +kernel
private theorem lG8f5 : enlaza baseL lG8.t lG8.d 2 lG8.v := by decide +kernel
private theorem lG8f6 : enlaza baseL lG8.t lG8.d 3 lG8.w := by decide +kernel
private theorem lG8f7 : exporta baseL lG8.k lG8.t lG8.p := by decide +kernel
private theorem sellolG8 : Certifica baseL lG8 :=
  ⟨lG8f0,lG8f1,lG8f2,lG8f3,lG8f4,lG8f5,lG8f6,lG8f7⟩
private theorem lS8 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG8.k lG8.p := sellolG8.ampliar (z.en (by decide +kernel))

private noncomputable def lR8_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-8-0.lc"
private theorem lR8_0ok : lR8_0.todas (comprobarLocal columnas lG8.k lG8.p) := by decide +kernel
private theorem lR8_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR8_0) := locales (lS8 z) lR8_0ok

private noncomputable def lR8_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-8-1.lc"
private theorem lR8_1ok : lR8_1.todas (comprobarLocal columnas lG8.k lG8.p) := by decide +kernel
private theorem lR8_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR8_1) := locales (lS8 z) lR8_1ok

private noncomputable def lG9 : Grupo := tomaGrupo% "datos/L5-9.serie"
private theorem lG9f0 : lG9.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG9f1 : buscar baseL lG9.b lG9.mascara lG9.t.a lG9.d.a lG9.a := by decide +kernel
private theorem lG9f2 : buscar baseL lG9.b lG9.mascara lG9.t.b lG9.d.b lG9.l := by decide +kernel
private theorem lG9f3 : buscar baseL lG9.b lG9.mascara lG9.t.c lG9.d.c lG9.c := by decide +kernel
private theorem lG9f4 : enlaza baseL lG9.t lG9.d 1 lG9.u := by decide +kernel
private theorem lG9f5 : enlaza baseL lG9.t lG9.d 2 lG9.v := by decide +kernel
private theorem lG9f6 : enlaza baseL lG9.t lG9.d 3 lG9.w := by decide +kernel
private theorem lG9f7 : exporta baseL lG9.k lG9.t lG9.p := by decide +kernel
private theorem sellolG9 : Certifica baseL lG9 :=
  ⟨lG9f0,lG9f1,lG9f2,lG9f3,lG9f4,lG9f5,lG9f6,lG9f7⟩
private theorem lS9 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG9.k lG9.p := sellolG9.ampliar (z.en (by decide +kernel))

private noncomputable def lR9_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-9-0.lc"
private theorem lR9_0ok : lR9_0.todas (comprobarLocal columnas lG9.k lG9.p) := by decide +kernel
private theorem lR9_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR9_0) := locales (lS9 z) lR9_0ok

private noncomputable def lR9_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-9-1.lc"
private theorem lR9_1ok : lR9_1.todas (comprobarLocal columnas lG9.k lG9.p) := by decide +kernel
private theorem lR9_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR9_1) := locales (lS9 z) lR9_1ok

private noncomputable def lG10 : Grupo := tomaGrupo% "datos/L5-10.serie"
private theorem lG10f0 : lG10.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG10f1 : buscar baseL lG10.b lG10.mascara lG10.t.a lG10.d.a lG10.a := by decide +kernel
private theorem lG10f2 : buscar baseL lG10.b lG10.mascara lG10.t.b lG10.d.b lG10.l := by decide +kernel
private theorem lG10f3 : buscar baseL lG10.b lG10.mascara lG10.t.c lG10.d.c lG10.c := by decide +kernel
private theorem lG10f4 : enlaza baseL lG10.t lG10.d 1 lG10.u := by decide +kernel
private theorem lG10f5 : enlaza baseL lG10.t lG10.d 2 lG10.v := by decide +kernel
private theorem lG10f6 : enlaza baseL lG10.t lG10.d 3 lG10.w := by decide +kernel
private theorem lG10f7 : exporta baseL lG10.k lG10.t lG10.p := by decide +kernel
private theorem sellolG10 : Certifica baseL lG10 :=
  ⟨lG10f0,lG10f1,lG10f2,lG10f3,lG10f4,lG10f5,lG10f6,lG10f7⟩
private theorem lS10 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG10.k lG10.p := sellolG10.ampliar (z.en (by decide +kernel))

private noncomputable def lR10_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-10-0.lc"
private theorem lR10_0ok : lR10_0.todas (comprobarLocal columnas lG10.k lG10.p) := by decide +kernel
private theorem lR10_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR10_0) := locales (lS10 z) lR10_0ok

private noncomputable def lG11 : Grupo := tomaGrupo% "datos/L5-11.serie"
private theorem lG11f0 : lG11.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG11f1 : buscar baseL lG11.b lG11.mascara lG11.t.a lG11.d.a lG11.a := by decide +kernel
private theorem lG11f2 : buscar baseL lG11.b lG11.mascara lG11.t.b lG11.d.b lG11.l := by decide +kernel
private theorem lG11f3 : buscar baseL lG11.b lG11.mascara lG11.t.c lG11.d.c lG11.c := by decide +kernel
private theorem lG11f4 : enlaza baseL lG11.t lG11.d 1 lG11.u := by decide +kernel
private theorem lG11f5 : enlaza baseL lG11.t lG11.d 2 lG11.v := by decide +kernel
private theorem lG11f6 : enlaza baseL lG11.t lG11.d 3 lG11.w := by decide +kernel
private theorem lG11f7 : exporta baseL lG11.k lG11.t lG11.p := by decide +kernel
private theorem sellolG11 : Certifica baseL lG11 :=
  ⟨lG11f0,lG11f1,lG11f2,lG11f3,lG11f4,lG11f5,lG11f6,lG11f7⟩
private theorem lS11 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG11.k lG11.p := sellolG11.ampliar (z.en (by decide +kernel))

private noncomputable def lR11_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-11-0.lc"
private theorem lR11_0ok : lR11_0.todas (comprobarLocal columnas lG11.k lG11.p) := by decide +kernel
private theorem lR11_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR11_0) := locales (lS11 z) lR11_0ok

private noncomputable def lR11_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-11-1.lc"
private theorem lR11_1ok : lR11_1.todas (comprobarLocal columnas lG11.k lG11.p) := by decide +kernel
private theorem lR11_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR11_1) := locales (lS11 z) lR11_1ok

private noncomputable def lG12 : Grupo := tomaGrupo% "datos/L5-12.serie"
private theorem lG12f0 : lG12.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG12f1 : buscar baseL lG12.b lG12.mascara lG12.t.a lG12.d.a lG12.a := by decide +kernel
private theorem lG12f2 : buscar baseL lG12.b lG12.mascara lG12.t.b lG12.d.b lG12.l := by decide +kernel
private theorem lG12f3 : buscar baseL lG12.b lG12.mascara lG12.t.c lG12.d.c lG12.c := by decide +kernel
private theorem lG12f4 : enlaza baseL lG12.t lG12.d 1 lG12.u := by decide +kernel
private theorem lG12f5 : enlaza baseL lG12.t lG12.d 2 lG12.v := by decide +kernel
private theorem lG12f6 : enlaza baseL lG12.t lG12.d 3 lG12.w := by decide +kernel
private theorem lG12f7 : exporta baseL lG12.k lG12.t lG12.p := by decide +kernel
private theorem sellolG12 : Certifica baseL lG12 :=
  ⟨lG12f0,lG12f1,lG12f2,lG12f3,lG12f4,lG12f5,lG12f6,lG12f7⟩
private theorem lS12 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG12.k lG12.p := sellolG12.ampliar (z.en (by decide +kernel))

private noncomputable def lR12_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-12-0.lc"
private theorem lR12_0ok : lR12_0.todas (comprobarLocal columnas lG12.k lG12.p) := by decide +kernel
private theorem lR12_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR12_0) := locales (lS12 z) lR12_0ok

private noncomputable def lR12_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-12-1.lc"
private theorem lR12_1ok : lR12_1.todas (comprobarLocal columnas lG12.k lG12.p) := by decide +kernel
private theorem lR12_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR12_1) := locales (lS12 z) lR12_1ok

private noncomputable def lG13 : Grupo := tomaGrupo% "datos/L5-13.serie"
private theorem lG13f0 : lG13.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG13f1 : buscar baseL lG13.b lG13.mascara lG13.t.a lG13.d.a lG13.a := by decide +kernel
private theorem lG13f2 : buscar baseL lG13.b lG13.mascara lG13.t.b lG13.d.b lG13.l := by decide +kernel
private theorem lG13f3 : buscar baseL lG13.b lG13.mascara lG13.t.c lG13.d.c lG13.c := by decide +kernel
private theorem lG13f4 : enlaza baseL lG13.t lG13.d 1 lG13.u := by decide +kernel
private theorem lG13f5 : enlaza baseL lG13.t lG13.d 2 lG13.v := by decide +kernel
private theorem lG13f6 : enlaza baseL lG13.t lG13.d 3 lG13.w := by decide +kernel
private theorem lG13f7 : exporta baseL lG13.k lG13.t lG13.p := by decide +kernel
private theorem sellolG13 : Certifica baseL lG13 :=
  ⟨lG13f0,lG13f1,lG13f2,lG13f3,lG13f4,lG13f5,lG13f6,lG13f7⟩
private theorem lS13 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG13.k lG13.p := sellolG13.ampliar (z.en (by decide +kernel))

private noncomputable def lR13_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-13-0.lc"
private theorem lR13_0ok : lR13_0.todas (comprobarLocal columnas lG13.k lG13.p) := by decide +kernel
private theorem lR13_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR13_0) := locales (lS13 z) lR13_0ok

private noncomputable def lR13_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-13-1.lc"
private theorem lR13_1ok : lR13_1.todas (comprobarLocal columnas lG13.k lG13.p) := by decide +kernel
private theorem lR13_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR13_1) := locales (lS13 z) lR13_1ok

private noncomputable def lG14 : Grupo := tomaGrupo% "datos/L5-14.serie"
private theorem lG14f0 : lG14.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG14f1 : buscar baseL lG14.b lG14.mascara lG14.t.a lG14.d.a lG14.a := by decide +kernel
private theorem lG14f2 : buscar baseL lG14.b lG14.mascara lG14.t.b lG14.d.b lG14.l := by decide +kernel
private theorem lG14f3 : buscar baseL lG14.b lG14.mascara lG14.t.c lG14.d.c lG14.c := by decide +kernel
private theorem lG14f4 : enlaza baseL lG14.t lG14.d 1 lG14.u := by decide +kernel
private theorem lG14f5 : enlaza baseL lG14.t lG14.d 2 lG14.v := by decide +kernel
private theorem lG14f6 : enlaza baseL lG14.t lG14.d 3 lG14.w := by decide +kernel
private theorem lG14f7 : exporta baseL lG14.k lG14.t lG14.p := by decide +kernel
private theorem sellolG14 : Certifica baseL lG14 :=
  ⟨lG14f0,lG14f1,lG14f2,lG14f3,lG14f4,lG14f5,lG14f6,lG14f7⟩
private theorem lS14 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG14.k lG14.p := sellolG14.ampliar (z.en (by decide +kernel))

private noncomputable def lR14_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-14-0.lc"
private theorem lR14_0ok : lR14_0.todas (comprobarLocal columnas lG14.k lG14.p) := by decide +kernel
private theorem lR14_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR14_0) := locales (lS14 z) lR14_0ok

private noncomputable def lG15 : Grupo := tomaGrupo% "datos/L5-15.serie"
private theorem lG15f0 : lG15.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG15f1 : buscar baseL lG15.b lG15.mascara lG15.t.a lG15.d.a lG15.a := by decide +kernel
private theorem lG15f2 : buscar baseL lG15.b lG15.mascara lG15.t.b lG15.d.b lG15.l := by decide +kernel
private theorem lG15f3 : buscar baseL lG15.b lG15.mascara lG15.t.c lG15.d.c lG15.c := by decide +kernel
private theorem lG15f4 : enlaza baseL lG15.t lG15.d 1 lG15.u := by decide +kernel
private theorem lG15f5 : enlaza baseL lG15.t lG15.d 2 lG15.v := by decide +kernel
private theorem lG15f6 : enlaza baseL lG15.t lG15.d 3 lG15.w := by decide +kernel
private theorem lG15f7 : exporta baseL lG15.k lG15.t lG15.p := by decide +kernel
private theorem sellolG15 : Certifica baseL lG15 :=
  ⟨lG15f0,lG15f1,lG15f2,lG15f3,lG15f4,lG15f5,lG15f6,lG15f7⟩
private theorem lS15 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG15.k lG15.p := sellolG15.ampliar (z.en (by decide +kernel))

private noncomputable def lR15_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-15-0.lc"
private theorem lR15_0ok : lR15_0.todas (comprobarLocal columnas lG15.k lG15.p) := by decide +kernel
private theorem lR15_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR15_0) := locales (lS15 z) lR15_0ok

private noncomputable def lR15_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-15-1.lc"
private theorem lR15_1ok : lR15_1.todas (comprobarLocal columnas lG15.k lG15.p) := by decide +kernel
private theorem lR15_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR15_1) := locales (lS15 z) lR15_1ok

private noncomputable def lG16 : Grupo := tomaGrupo% "datos/L5-16.serie"
private theorem lG16f0 : lG16.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG16f1 : buscar baseL lG16.b lG16.mascara lG16.t.a lG16.d.a lG16.a := by decide +kernel
private theorem lG16f2 : buscar baseL lG16.b lG16.mascara lG16.t.b lG16.d.b lG16.l := by decide +kernel
private theorem lG16f3 : buscar baseL lG16.b lG16.mascara lG16.t.c lG16.d.c lG16.c := by decide +kernel
private theorem lG16f4 : enlaza baseL lG16.t lG16.d 1 lG16.u := by decide +kernel
private theorem lG16f5 : enlaza baseL lG16.t lG16.d 2 lG16.v := by decide +kernel
private theorem lG16f6 : enlaza baseL lG16.t lG16.d 3 lG16.w := by decide +kernel
private theorem lG16f7 : exporta baseL lG16.k lG16.t lG16.p := by decide +kernel
private theorem sellolG16 : Certifica baseL lG16 :=
  ⟨lG16f0,lG16f1,lG16f2,lG16f3,lG16f4,lG16f5,lG16f6,lG16f7⟩
private theorem lS16 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG16.k lG16.p := sellolG16.ampliar (z.en (by decide +kernel))

private noncomputable def lR16_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-16-0.lc"
private theorem lR16_0ok : lR16_0.todas (comprobarLocal columnas lG16.k lG16.p) := by decide +kernel
private theorem lR16_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR16_0) := locales (lS16 z) lR16_0ok

private noncomputable def lR16_1 : Coleccion ReglaLocal := tomaTramo% "datos/L5-16-1.lc"
private theorem lR16_1ok : lR16_1.todas (comprobarLocal columnas lG16.k lG16.p) := by decide +kernel
private theorem lR16_1ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR16_1) := locales (lS16 z) lR16_1ok

private noncomputable def lG17 : Grupo := tomaGrupo% "datos/L5-17.serie"
private theorem lG17f0 : lG17.t.bien baseL.n baseL.w := by decide +kernel
private theorem lG17f1 : buscar baseL lG17.b lG17.mascara lG17.t.a lG17.d.a lG17.a := by decide +kernel
private theorem lG17f2 : buscar baseL lG17.b lG17.mascara lG17.t.b lG17.d.b lG17.l := by decide +kernel
private theorem lG17f3 : buscar baseL lG17.b lG17.mascara lG17.t.c lG17.d.c lG17.c := by decide +kernel
private theorem lG17f4 : enlaza baseL lG17.t lG17.d 1 lG17.u := by decide +kernel
private theorem lG17f5 : enlaza baseL lG17.t lG17.d 2 lG17.v := by decide +kernel
private theorem lG17f6 : enlaza baseL lG17.t lG17.d 3 lG17.w := by decide +kernel
private theorem lG17f7 : exporta baseL lG17.k lG17.t lG17.p := by decide +kernel
private theorem sellolG17 : Certifica baseL lG17 :=
  ⟨lG17f0,lG17f1,lG17f2,lG17f3,lG17f4,lG17f5,lG17f6,lG17f7⟩
private theorem lS17 {M : Mundo} (z : Amplia baseL M bancosL) :
    Serie M lG17.k lG17.p := sellolG17.ampliar (z.en (by decide +kernel))

private noncomputable def lR17_0 : Coleccion ReglaLocal := tomaTramo% "datos/L5-17-0.lc"
private theorem lR17_0ok : lR17_0.todas (comprobarLocal columnas lG17.k lG17.p) := by decide +kernel
private theorem lR17_0ac {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) (bancoLocal lR17_0) := locales (lS17 z) lR17_0ok

noncomputable def bancoL : Banco := (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR1_0) (bancoLocal lR1_1)) (Coleccion.rama (bancoLocal lR1_2) (Coleccion.rama (bancoLocal lR1_3) (bancoLocal lR1_4)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR1_5) (Coleccion.rama (bancoLocal lR1_6) (bancoLocal lR1_7))) (Coleccion.rama (bancoLocal lR1_8) (Coleccion.rama (bancoLocal lR1_9) (bancoLocal lR2_0))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR2_1) (Coleccion.rama (bancoLocal lR2_2) (bancoLocal lR2_3))) (Coleccion.rama (bancoLocal lR2_4) (Coleccion.rama (bancoLocal lR3_0) (bancoLocal lR3_1)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR3_2) (Coleccion.rama (bancoLocal lR3_3) (bancoLocal lR4_0))) (Coleccion.rama (bancoLocal lR4_1) (Coleccion.rama (bancoLocal lR4_2) (bancoLocal lR5_0)))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR5_1) (bancoLocal lR5_2)) (Coleccion.rama (bancoLocal lR6_0) (Coleccion.rama (bancoLocal lR6_1) (bancoLocal lR7_0)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR7_1) (Coleccion.rama (bancoLocal lR8_0) (bancoLocal lR8_1))) (Coleccion.rama (bancoLocal lR9_0) (Coleccion.rama (bancoLocal lR9_1) (bancoLocal lR10_0))))) (Coleccion.rama (Coleccion.rama (Coleccion.rama (bancoLocal lR11_0) (Coleccion.rama (bancoLocal lR11_1) (bancoLocal lR12_0))) (Coleccion.rama (bancoLocal lR12_1) (Coleccion.rama (bancoLocal lR13_0) (bancoLocal lR13_1)))) (Coleccion.rama (Coleccion.rama (bancoLocal lR14_0) (Coleccion.rama (bancoLocal lR15_0) (bancoLocal lR15_1))) (Coleccion.rama (bancoLocal lR16_0) (Coleccion.rama (bancoLocal lR16_1) (bancoLocal lR17_0)))))))

theorem acreditaL {M : Mundo} {P : Textos → Prop} (z : Amplia baseL M bancosL) :
    Acredita (Marco M columnas P) bancoL :=
  (acreditar (acreditar (acreditar (acreditar (acreditar (lR1_0ac z) (lR1_1ac z)) (acreditar (lR1_2ac z) (acreditar (lR1_3ac z) (lR1_4ac z)))) (acreditar (acreditar (lR1_5ac z) (acreditar (lR1_6ac z) (lR1_7ac z))) (acreditar (lR1_8ac z) (acreditar (lR1_9ac z) (lR2_0ac z))))) (acreditar (acreditar (acreditar (lR2_1ac z) (acreditar (lR2_2ac z) (lR2_3ac z))) (acreditar (lR2_4ac z) (acreditar (lR3_0ac z) (lR3_1ac z)))) (acreditar (acreditar (lR3_2ac z) (acreditar (lR3_3ac z) (lR4_0ac z))) (acreditar (lR4_1ac z) (acreditar (lR4_2ac z) (lR5_0ac z)))))) (acreditar (acreditar (acreditar (acreditar (lR5_1ac z) (lR5_2ac z)) (acreditar (lR6_0ac z) (acreditar (lR6_1ac z) (lR7_0ac z)))) (acreditar (acreditar (lR7_1ac z) (acreditar (lR8_0ac z) (lR8_1ac z))) (acreditar (lR9_0ac z) (acreditar (lR9_1ac z) (lR10_0ac z))))) (acreditar (acreditar (acreditar (lR11_0ac z) (acreditar (lR11_1ac z) (lR12_0ac z))) (acreditar (lR12_1ac z) (acreditar (lR13_0ac z) (lR13_1ac z)))) (acreditar (acreditar (lR14_0ac z) (acreditar (lR15_0ac z) (lR15_1ac z))) (acreditar (lR16_0ac z) (acreditar (lR16_1ac z) (lR17_0ac z)))))))

#print axioms acreditaL

end Particion592.Nucleo.Caso5
