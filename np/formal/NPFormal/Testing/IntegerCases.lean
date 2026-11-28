import Std
set_option autoImplicit false

namespace NPFormal.Testing.IntegerCases

def thresholds (n : Nat) : List Int :=
  (((List.range (n+5)).map (fun k => Int.ofNat k-2))++
    [-((2^127 : Nat) : Int)-1,-((2^127 : Nat) : Int),((2^127 : Nat) : Int)-1,
      ((2^127 : Nat) : Int),((2^128 : Nat) : Int)]).eraseDups

def signedValues : List Int :=
  (((List.range 515).map (fun i => Int.ofNat i-257))++
    (List.range 128).flatMap (fun i =>
      let p : Int := Int.ofNat (2^(i+1))
      [p-1,p,p+1,-p-1,-p,-p+1])).eraseDups

def fieldValues : List (List Int) :=
  ([[]]++[-2,-1,0,1,2].map (fun a => [a])++
    [-2,-1,0,1,2].flatMap (fun a => [-2,-1,0,1,2].map (fun b => [a,b]))++
    [-2,-1,0,1,2].flatMap (fun a => [-2,-1,0,1,2].flatMap (fun b =>
      [-2,-1,0,1,2].map (fun c => [a,b,c])))++
    [[-((2^128 : Nat) : Int),((2^127 : Nat) : Int)-1],
      [-((2^128 : Nat) : Int)-1,0],[-1,0,-1,0]]).eraseDups

def subtractionValues : List (Int × Int) :=
  (((List.range 17).flatMap (fun a => (List.range 17).map (fun b => (Int.ofNat a-8,Int.ofNat b-8))))++
    [-((2^128 : Nat) : Int),-1,0,1,((2^127 : Nat) : Int)].flatMap (fun a =>
      [-((2^128 : Nat) : Int),-1,0,1,((2^127 : Nat) : Int)].map (fun b => (a,b)))).eraseDups

end NPFormal.Testing.IntegerCases
