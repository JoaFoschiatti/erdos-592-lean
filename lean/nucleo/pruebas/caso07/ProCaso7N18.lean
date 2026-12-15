import LeerEspejoK
import LocCaso7
import CargarProdK
open Particion592.Nucleo
namespace Particion592.Nucleo.Caso7
set_option maxHeartbeats 0
set_option maxRecDepth 131072
set_option Elab.async false

noncomputable def pg18extra : Nat := tomaNumero% "datos/P7-18.extra"
noncomputable def pg18M : Mundo := presenta baseL 18 pg18extra

private noncomputable def pg18G : Grupo := tomaGrupo% "datos/P7-18.serie"
private theorem pg18Gf0 : pg18G.t.bien pg18M.n pg18M.w := by decide +kernel
private theorem pg18Gf1 : buscar pg18M pg18G.b pg18G.mascara pg18G.t.a pg18G.d.a pg18G.a := by decide +kernel
private theorem pg18Gf2 : buscar pg18M pg18G.b pg18G.mascara pg18G.t.b pg18G.d.b pg18G.l := by decide +kernel
private theorem pg18Gf3 : buscar pg18M pg18G.b pg18G.mascara pg18G.t.c pg18G.d.c pg18G.c := by decide +kernel
private theorem pg18Gf4 : enlaza pg18M pg18G.t pg18G.d 1 pg18G.u := by decide +kernel
private theorem pg18Gf5 : enlaza pg18M pg18G.t pg18G.d 2 pg18G.v := by decide +kernel
private theorem pg18Gf6 : enlaza pg18M pg18G.t pg18G.d 3 pg18G.w := by decide +kernel
private theorem reglaspg18G : Reglas pg18M pg18G :=
  ⟨pg18Gf0,pg18Gf1,pg18Gf2,pg18Gf3,pg18Gf4,pg18Gf5,pg18Gf6⟩

private noncomputable def pg18F : Placa := tomaPlaca% "datos/P7-18.placa"
private theorem pg18Ff0 : pg18F.normal := by decide +kernel
private theorem pg18Ff1 : sinLetras pg18F.n pg18F.nodos := by decide +kernel
private theorem pg18Ff2 : pg18F.giros := by decide +kernel
private theorem pg18Ff3 : seguidas pg18F.m pg18F.nodos pg18F.cola pg18F.reforzar := by decide +kernel
private theorem pg18Ff4 : presenteEn pg18F.n pg18F.nodos pg18F.pago pg18F.acierto := by decide +kernel
private theorem pg18Ff5 : presenteEn pg18F.n pg18F.nodos pg18F.falta pg18F.fallo := by decide +kernel
private theorem pg18Ff6 : buscar pg18M pg18G.b pg18G.mascara pg18F.idiomas pg18F.destinos pg18F.busqueda := by decide +kernel
private theorem pg18Ff7 : saltos pg18M pg18F.n pg18F.nodos pg18F.falta pg18F.idiomas pg18F.destinos := by decide +kernel
private theorem pg18Ff8 : bordes pg18M.n pg18F.n pg18G.t pg18F.nodos pg18F.pago pg18F.cola := by decide +kernel
private theorem pg18Ff9 : pg18F.publica := by decide +kernel
private theorem listapg18F : Lista pg18M pg18G pg18F :=
  ⟨pg18Ff0,pg18Ff1,pg18Ff2,pg18Ff3,pg18Ff4,pg18Ff5,pg18Ff6,pg18Ff7,pg18Ff8,pg18Ff9⟩

private noncomputable def pg18T : TablaProducto := tomaProducto% "datos/P7-18.prod"
private theorem pg18Tf0 : pg18M.w=28 := by decide +kernel
private theorem pg18Tf1 : acaba pg18M.n pg18T.t := by decide +kernel
private theorem pg18Tf2 : registro pg18M.m pg18T.inicio.cant pg18T.t pg18T.inicio.datos := by decide +kernel
private theorem pg18Tf3 : indica pg18M.m pg18T.lista pg18T.inicio.control := by decide +kernel
private theorem pg18Tf4 : carga pg18M.m pg18T.lista pg18T.t pg18T.v pg18T.completar := by decide +kernel
private theorem pg18Tf5 : buscar pg18M pg18T.b pg18T.mascara pg18T.t.a pg18T.d.x pg18T.da := by decide +kernel
private theorem pg18Tf6 : buscar pg18M pg18T.b pg18T.mascara pg18T.t.b pg18T.d.y pg18T.db := by decide +kernel
private theorem pg18Tf7 : enLetra pg18M pg18T.t pg18T.d 1 pg18T.uno := by decide +kernel
private theorem pg18Tf8 : enLetra pg18M pg18T.t pg18T.d 2 pg18T.dos := by decide +kernel
private theorem pg18Tf9 : enLetra pg18M pg18T.t pg18T.d 3 pg18T.tres := by decide +kernel
private theorem pg18Tf10 : porTres pg18M pg18T.t pg18T.v pg18T.d pg18T.separador := by decide +kernel
private theorem prodpg18T : Probada pg18M pg18T :=
  ⟨pg18Tf0,pg18Tf1,pg18Tf2,pg18Tf3,pg18Tf4,pg18Tf5,pg18Tf6,pg18Tf7,pg18Tf8,pg18Tf9,pg18Tf10⟩

private noncomputable def pg18Z : Pliego := tomaPliego% "datos/P7-18.esp"
private theorem pg18If0 : cumpleCero pg18M.n pg18Z.x pg18Z.valor := by decide +kernel
private theorem pg18If1 : buscar pg18M 18 pg18G.mascara pg18Z.x.pred pg18Z.x.bruto pg18Z.x.direcciones := by decide +kernel
private theorem pg18If2 : verificarArco pg18M pg18Z.x pg18Z.y pg18Z.valor 1 pg18Z.d.a := by decide +kernel
private theorem pg18If3 : verificarArco pg18M pg18Z.x pg18Z.y pg18Z.valor 2 pg18Z.d.b := by decide +kernel
private theorem pg18If4 : verificarArco pg18M pg18Z.x pg18Z.y pg18Z.valor 3 pg18Z.d.c := by decide +kernel
private theorem pg18I : Movimientos pg18M 18 pg18G.mascara pg18Z.x pg18Z.y pg18Z.valor pg18Z.d :=
  ⟨pg18If0,pg18If1,pg18If2,pg18If3,pg18If4⟩
private theorem pg18Df0 : cumpleCero pg18M.n pg18Z.y pg18Z.valor := by decide +kernel
private theorem pg18Df1 : buscar pg18M 18 pg18G.mascara pg18Z.y.pred pg18Z.y.bruto pg18Z.y.direcciones := by decide +kernel
private theorem pg18Df2 : verificarArco pg18M pg18Z.y pg18Z.x pg18Z.valor 1 pg18Z.e.a := by decide +kernel
private theorem pg18Df3 : verificarArco pg18M pg18Z.y pg18Z.x pg18Z.valor 2 pg18Z.e.b := by decide +kernel
private theorem pg18Df4 : verificarArco pg18M pg18Z.y pg18Z.x pg18Z.valor 3 pg18Z.e.c := by decide +kernel
private theorem pg18D : Movimientos pg18M 18 pg18G.mascara pg18Z.y pg18Z.x pg18Z.valor pg18Z.e :=
  ⟨pg18Df0,pg18Df1,pg18Df2,pg18Df3,pg18Df4⟩

private theorem pg18par : sincronas pg18Z.d pg18Z.e := by decide +kernel
private theorem pg18letras : muestraE pg18M pg18Z.x pg18Z.y pg18Z.lenguas := by decide +kernel

private noncomputable def pg18espejos := pg18Z.lenguas
private theorem pg18gira {A : Mundo} (h : Coinciden pg18M A 18) :
    pg18espejos.fiel A :=
  pliego_bien (p:=pg18Z) pg18I pg18D (by decide +kernel) (by decide +kernel)
    pg18par pg18letras h

private noncomputable def pg18Y0 : Coleccion Testigo := tomaTestigos% "datos/P7-18-0.ped"
private theorem okpg18Y0 : pg18Y0.todas
    (Testigo.ver columnas pg18F.carta pg18T.inicio pg18espejos) := by decide +kernel

private noncomputable def pg18Y1 : Coleccion Testigo := tomaTestigos% "datos/P7-18-1.ped"
private theorem okpg18Y1 : pg18Y1.todas
    (Testigo.ver columnas pg18F.carta pg18T.inicio pg18espejos) := by decide +kernel

private noncomputable def pg18Y2 : Coleccion Testigo := tomaTestigos% "datos/P7-18-2.ped"
private theorem okpg18Y2 : pg18Y2.todas
    (Testigo.ver columnas pg18F.carta pg18T.inicio pg18espejos) := by decide +kernel

private noncomputable def pg18Y3 : Coleccion Testigo := tomaTestigos% "datos/P7-18-3.ped"
private theorem okpg18Y3 : pg18Y3.todas
    (Testigo.ver columnas pg18F.carta pg18T.inicio pg18espejos) := by decide +kernel

private noncomputable def pg18Y4 : Coleccion Testigo := tomaTestigos% "datos/P7-18-4.ped"
private theorem okpg18Y4 : pg18Y4.todas
    (Testigo.ver columnas pg18F.carta pg18T.inicio pg18espejos) := by decide +kernel

noncomputable def pg18Banco : Banco := (Coleccion.rama (Coleccion.rama (bancoP pg18Y0) (bancoP pg18Y1)) (Coleccion.rama (bancoP pg18Y2) (Coleccion.rama (bancoP pg18Y3) (bancoP pg18Y4))))

theorem pg18Verificado {A : Mundo} (z : Muerto A) (h : Coinciden pg18M A 18) :
    Acredita (Excepcion A columnas) pg18Banco := by
  have a := listapg18F.menu reglaspg18G (M:=A) h
  have u := prodpg18T.correcta (M:=A) h z
  exact (acreditar (acreditar (aceptaP z a u (pg18gira h) okpg18Y0) (aceptaP z a u (pg18gira h) okpg18Y1)) (acreditar (aceptaP z a u (pg18gira h) okpg18Y2) (acreditar (aceptaP z a u (pg18gira h) okpg18Y3) (aceptaP z a u (pg18gira h) okpg18Y4))))

#print axioms pg18Verificado

end Particion592.Nucleo.Caso7
