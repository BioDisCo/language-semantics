pub enum Operation {
    Add(f64),
    Multiply { factor: f64 },
}

impl Operation {
    pub fn apply(&self, x: f64) -> f64 {
        let value = x;
        match *self {
            Self::Multiply { factor: y } => y * value,
            Self::Add(ref y) => value + y,
        }
    }
}

pub struct Sensor;

impl Sensor {
    pub fn read(&self, x: f64) -> Result<f64, ()> {
        if self.ready() && self.accepts(x) {
            return Ok(x);
        }
        let y = self.fallback(x)?;
        Ok(y)
    }

    fn ready(&self) -> bool {
        true
    }
    fn accepts(&self, x: f64) -> bool {
        x > 0.0
    }
    fn fallback(&self, x: f64) -> Result<f64, ()> {
        Ok(x)
    }
}

impl Sensor {
    pub fn weighted(&self, readings: &[(f64, f64)]) -> f64 {
        let mut total = 0.0;
        for (x, w) in readings {
            total += x * w;
        }
        total
    }
}

pub enum Action {
    Store(f64),
    Remove,
    Ignore,
}

pub fn update_stack(mut stack: Vec<f64>, action: Action) -> Vec<f64> {
    match action {
        Action::Store(x) => {
            stack.push(x);
        }
        Action::Remove => {
            let _old = stack.pop();
        }
        Action::Ignore => {}
    }
    stack
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn stack_order() {
        assert_eq!(
            update_stack(vec![4.0, 7.0], Action::Store(3.0)),
            vec![4.0, 7.0, 3.0]
        );
        assert_eq!(update_stack(vec![4.0, 7.0], Action::Remove), vec![4.0]);
        assert_eq!(update_stack(Vec::new(), Action::Remove), Vec::<f64>::new());
    }
}

pub struct Readings {
    samples: std::collections::HashMap<String, f64>,
}

impl Readings {
    pub fn record(&mut self, key: &str, value: f64) -> Result<(), ()> {
        self.samples.insert(key.to_string(), value);
        if value < 0.0 {
            return Err(());
        }
        Ok(())
    }

    pub fn accepted(&mut self, key: &str, value: f64) -> Result<f64, ()> {
        self.record(key, value)?;
        Ok(value)
    }
}

struct Sample {
    value: f64,
}

fn interpret(sample: &mut Sample) -> f64 {
    sample.value
}

pub fn first_components(pairs: &[(f64, f64)]) -> f64 {
    let mut total = 0.0;
    for (value, _) in pairs {
        total += interpret(&mut Sample { value: *value });
    }
    total
}

pub fn starts_with_delta(text: &str) -> bool {
    text.starts_with('Δ')
}

pub trait Scalar: std::ops::Mul<f64, Output = Self> + Sized {}
impl Scalar for f64 {}

pub fn generic_scale<T: Scalar>(value: T, factor: f64) -> T {
    value * factor
}

pub enum Triple {
    Reading { first: f64, second: f64, last: f64 },
    Absent,
}

impl Triple {
    pub fn fields(&self) -> Option<(f64, f64, f64)> {
        match *self {
            Self::Reading {
                first,
                second,
                last,
            } => Some((first, second, last)),
            _ => None,
        }
    }

    pub fn difference(&self) -> f64 {
        if let Some((a, b, c)) = self.fields() {
            return (a - b) * c;
        }
        0.0
    }
}

#[test]
fn numeric_and_named_fields() {
    assert_eq!(generic_scale(4.0, 3.0), 12.0);
    assert_eq!(
        Triple::Reading {
            first: 7.0,
            second: 2.0,
            last: 3.0
        }
        .difference(),
        15.0
    );
    assert_eq!(Triple::Absent.difference(), 0.0);
}

pub fn until_negative(values: &[f64]) -> f64 {
    let mut total = 0.0;
    for value in values {
        if *value < 0.0 {
            break;
        }
        total += *value;
    }
    total
}

pub fn until_zero(values: &[Option<f64>]) -> Option<f64> {
    let mut total = 0.0;
    for value in values {
        let v = (*value)?;
        if v == 0.0 {
            break;
        }
        total += v;
    }
    Some(total)
}

pub fn select_reading(value: Result<Option<f64>, f64>) -> f64 {
    match value {
        Ok(Some(x)) => x,
        Ok(None) => 0.0,
        Err(x) => -x,
    }
}

#[test]
fn option_result_patterns_and_stopping() {
    assert_eq!(select_reading(Ok(Some(3.0))), 3.0);
    assert_eq!(select_reading(Ok(None)), 0.0);
    assert_eq!(select_reading(Err(2.0)), -2.0);
    assert_eq!(until_negative(&[3.0, -1.0, 9.0]), 3.0);
    assert_eq!(until_zero(&[Some(3.0), Some(0.0), None]), Some(3.0));
    assert_eq!(until_zero(&[Some(3.0), None]), None);
}

fn rotate_apply(
    mut queue: std::collections::VecDeque<usize>,
    f: impl Fn(usize) -> usize,
) -> (std::collections::VecDeque<usize>,) {
    for _ in 0..queue.len() {
        let front = queue.pop_front();
        if let Some(value) = front {
            queue.push_back(f(value));
        }
    }
    (queue,)
}

#[test]
fn deque_range_callback_and_singleton_tuple() {
    assert_eq!(rotate_apply([2, 1, 3].into(), |v| v + 1).0, [3, 2, 4]);
    assert!(rotate_apply(Default::default(), |v| v + 1).0.is_empty());
}

fn plus_one(x: usize) -> usize {
    x + 1
}
fn map_successor(xs: Vec<usize>) -> Vec<usize> {
    let items: Vec<_> = xs.into_iter().map(plus_one).collect();
    items
}
#[test]
fn function_items_are_passed_to_iterators() {
    assert_eq!(map_successor(vec![0, 3]), [1, 4]);
}

#[derive(Clone, Debug, PartialEq)]
pub struct Journal {
    items: Vec<usize>,
}

impl Journal {
    fn append(&mut self, tail: Vec<usize>) {
        self.items.extend(tail);
    }

    fn replacement(&self, head: Result<Vec<usize>, ()>) -> Result<Self, ()> {
        let items = head?;
        let mut next = self.clone();
        next.items = items;
        Ok(next)
    }

    fn revise(&mut self, head: Result<Vec<usize>, ()>, tail: Vec<usize>) -> Result<(), ()> {
        *self = self.replacement(head)?;
        self.append(tail);
        Ok(())
    }
}

#[test]
fn fallible_replacement_is_sequenced_before_appending() {
    let mut store = Journal { items: vec![1] };
    assert!(store.revise(Err(()), vec![3]).is_err());
    assert_eq!(store.items, [1]);
    assert!(store.revise(Ok(vec![2]), vec![3]).is_ok());
    assert_eq!(store.items, [2, 3]);
}

pub fn sole(xs: &[usize]) -> Option<usize> {
    match xs {
        [value] => Some(*value),
        _ => None,
    }
}

pub fn delimit(c: char) -> bool {
    match c {
        '·' | '*' | '×' => true,
        _ => false,
    }
}

pub fn bytes_after_dot(input: &[u8]) -> &[u8] {
    match input {
        [b'.'] => &input[1..],
        _ => &input[..0],
    }
}

fn first_char(text: &str) -> (Option<char>, &str) {
    let mut chars = text.chars();
    let first = chars.next();
    (first, chars.as_str())
}

#[test]
fn consumes_one_scalar() {
    assert_eq!(first_char("°C"), (Some('°'), "C"));
    assert_eq!(first_char(""), (None, ""));
}

fn remove_and_sort(mut values: Vec<usize>, index: usize) -> (usize, Vec<usize>) {
    let removed = values.swap_remove(index);
    values.sort_unstable_by_key(|x| *x);
    (removed, values)
}
#[test]
fn removal_and_sort() {
    assert_eq!(remove_and_sort(vec![4, 1, 7, 3], 0), (4, vec![1, 3, 7]));
}

fn weighted(items: &[usize]) -> usize {
    items.iter().fold(0, |acc, item| 2 * acc + item)
}

#[test]
fn folds_in_argument_order() {
    assert_eq!(weighted(&[2, 5]), 9);
}

struct Pair<T> {
    a: T,
    b: T,
}
trait ProductValue {
    fn times(self, other: Self) -> Self;
}
impl ProductValue for i64 {
    fn times(self, other: Self) -> Self {
        self * other
    }
}
impl<T> From<(T, T)> for Pair<T> {
    fn from(pair: (T, T)) -> Self {
        Self {
            a: pair.0,
            b: pair.1,
        }
    }
}
impl<T: ProductValue> Pair<T> {
    fn product(self) -> T {
        self.a.times(self.b)
    }
}
#[test]
fn product_of_generic_pair() {
    assert_eq!(Pair { a: 3_i64, b: -4 }.product(), -12);
}

pub fn scaled_shift(input: f64, scale: f64, offset: f64) -> f64 {
    input.mul_add(scale, offset)
}

#[test]
fn scaled_then_shifted() {
    assert_eq!(scaled_shift(2.0, 3.0, -4.0), 2.0);
}

fn shift_by_reading(bits: u64, exponent: f64) -> u64 {
    bits << ((exponent.clamp(0.0, 40.0) as i32).unsigned_abs())
}

#[test]
fn shift_uses_checked_window() {
    assert_eq!(shift_by_reading(3, 5.5), 96);
}

pub fn result_branches(value: Result<f64, f64>) -> f64 {
    if let Err(error) = value {
        return -error;
    }
    if let Ok(reading) = value {
        return reading;
    }
    0.0
}

#[test]
fn branches_select_the_result_payload() {
    assert_eq!(result_branches(Ok(7.0)), 7.0);
    assert_eq!(result_branches(Err(2.0)), -2.0);
}

fn widen_integer(value: i32) -> f64 {
    value as f64
}

#[test]
fn integer_cast_retains_sign_and_low_bits() {
    assert_eq!(widen_integer(i32::MIN + 1), -2147483647.0);
}

fn half_remainder(value: f64, divisor: f64) -> f64 {
    (value % divisor) + 0.5
}

#[test]
fn signed_remainder_and_binary_literal() {
    assert_eq!(half_remainder(-5.0, 3.0), -1.5);
}

fn tuple_arguments((a, b): (i32, i32), (c, d): (i32, i32)) -> i32 {
    a - b + c - d
}

#[test]
fn separate_argument_patterns_keep_their_own_fields() {
    assert_eq!(tuple_arguments((4, 3), (2, 1)), 2);
}

fn nonnegative_sum(values: Vec<f64>) -> Result<f64, f64> {
    let mut total = 0.0;
    for value in values {
        if value < 0.0 {
            return Err(value);
        }
        total += value;
    }
    Ok(total)
}

#[test]
fn failure_inside_loop_observes_first_input_error() {
    assert_eq!(nonnegative_sum(vec![5.0, -2.0, -3.0]), Err(-2.0));
}

fn choose_pair(input: Option<((i32,), i32)>) -> i32 {
    match input {
        Some(((first,), second)) => first - second,
        None => 0,
    }
}

#[test]
fn nested_tuple_patterns_bind_each_position() {
    assert_eq!(choose_pair(Some(((7,), 3))), 4);
    assert_eq!(choose_pair(None), 0);
}

mod arithmetic {
    pub fn square(v: f64) -> f64 {
        v * v
    }
}
pub fn exp_square(v: f64) -> f64 {
    arithmetic::square(v).exp()
}

#[test]
fn positive_exp_square() {
    assert_eq!(exp_square(2.0), 4.0_f64.exp());
}

fn require_pair(left: Option<i32>, right: Result<i32, i32>) -> i32 {
    let Some(a) = left else {
        return -1;
    };
    let Ok(b) = right else {
        return a;
    };
    a + b
}

#[test]
fn let_else_returns_before_the_continuation() {
    assert_eq!(require_pair(None, Ok(2)), -1);
    assert_eq!(require_pair(Some(3), Err(4)), 3);
    assert_eq!(require_pair(Some(3), Ok(4)), 7);
}

struct Choice(i32);

impl From<i16> for Choice {
    fn from(value: i16) -> Self {
        Self(i32::from(value) + i32::from(value))
    }
}

impl From<i32> for Choice {
    fn from(value: i32) -> Self {
        Self(value)
    }
}

#[test]
fn trait_arguments_select_distinct_bodies() {
    assert_eq!(Choice::from(4i16).0, 8);
    assert_eq!(Choice::from(4i32).0, 4);
}

use std::hash::{Hash, Hasher};

fn combined_hash(a: i64, b: i64) -> isize {
    let mut state = std::hash::DefaultHasher::new();
    a.hash(&mut state);
    b.hash(&mut state);
    state.finish() as isize
}

#[test]
fn both_hash_inputs_reach_the_hasher() {
    let mut expected = std::hash::DefaultHasher::new();
    (7_i64, -2_i64).hash(&mut expected);
    assert_eq!(combined_hash(7, -2), expected.finish() as isize);
}

pub fn guarded_value(value: Option<i64>, floor: i64) -> i64 {
    match value {
        Some(n) if n > floor => n,
        Some(n) if n > 0 => 0,
        _ => floor,
    }
}

#[test]
fn guarded_arms_fall_through_in_order() {
    assert_eq!(guarded_value(Some(8), 3), 8);
    assert_eq!(guarded_value(Some(3), 3), 0);
    assert_eq!(guarded_value(Some(-2), 3), 3);
    assert_eq!(guarded_value(None, -5), -5);
}

struct OrderedReadings(Vec<i64>);

impl Hash for OrderedReadings {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut values = self.0.clone();
        values.sort_by(|x, y| x.cmp(y));
        for value in values {
            value.hash(state);
        }
    }
}

fn transform(input: Result<i64, i64>, fallback: Result<i64, i64>) -> Result<i64, i64> {
    if let Ok(value) = input {
        Ok(value)
    } else {
        let n = fallback?;
        Ok(-n)
    }
}

#[test]
fn branches_and_borrowed_state() {
    assert_eq!(transform(Ok(7), Err(2)), Ok(7));
    assert_eq!(transform(Err(1), Err(2)), Err(2));
    assert_eq!(transform(Err(1), Ok(9)), Ok(-9));
    let mut actual = std::hash::DefaultHasher::new();
    OrderedReadings(vec![7, -2]).hash(&mut actual);
    assert_eq!(actual.finish() as isize, combined_hash(-2, 7));
}

pub fn with_sample(mut readings: Readings, key: String, value: f64) -> Readings {
    readings.samples.insert(key, value);
    readings
}

impl Sample {
    fn replace(&mut self, value: f64) {
        self.value = value;
    }
}

fn discard_then_read(label: String, sample: Sample) -> f64 {
    drop(label);
    sample.value
}

#[test]
fn implicit_unit_result_keeps_updated_fields() {
    let mut sample = Sample { value: 1.0 };
    sample.replace(2.0);
    assert_eq!(discard_then_read(String::new(), sample), 2.0);
}

fn select_reading_result(flag: bool, input: Result<i64, i64>, alt: i64) -> Result<i64, i64> {
    let value = if flag { input? } else { alt };
    Ok(-value)
}

fn select_reading_option(flag: bool, input: Option<i64>, alt: i64) -> Option<i64> {
    let value = if flag {
        alt
    } else {
        let n = input?;
        -n
    };
    Some(value)
}

#[test]
fn initializer_propagates_only_the_selected_error() {
    assert_eq!(select_reading_result(true, Err(4), 3), Err(4));
    assert_eq!(select_reading_result(false, Err(4), 3), Ok(-3));
    assert_eq!(select_reading_option(true, None, 3), Some(3));
    assert_eq!(select_reading_option(false, Some(4), 3), Some(-4));
    assert_eq!(select_reading_option(false, None, 3), None);
}

const LIMIT: usize = 6;

pub fn capped(xs: Option<(&str, &usize)>) -> usize {
    let Some((_, &n)) = xs else {
        return 0;
    };
    let limit = || LIMIT;
    if n < limit() {
        n
    } else {
        LIMIT
    }
}

pub struct ReadingResult(pub Result<usize, usize>);
impl ReadingResult {
    pub fn read(self) -> Result<usize, usize> {
        self.0
    }
}

pub fn chained(value: Result<ReadingResult, usize>) -> Result<usize, usize> {
    let result = value?.read()?;
    Ok(result)
}

#[test]
fn chained_errors_and_closure_values() {
    assert_eq!(capped(None), 0);
    assert_eq!(capped(Some(("slot", &9))), 6);
    assert_eq!(capped(Some(("slot", &3))), 3);
    assert_eq!(chained(Err(2)), Err(2));
    assert_eq!(chained(Ok(ReadingResult(Err(3)))), Err(3));
    assert_eq!(chained(Ok(ReadingResult(Ok(4)))), Ok(4));
}

pub fn name_or_default(name: &Option<String>, default: String) -> String {
    if let Some(ref s) = *name {
        return s.clone();
    }
    default
}

#[test]
fn borrowed_name() {
    let name = Some("x".to_string());
    assert_eq!(name_or_default(&name, "y".to_string()), "x");
    assert_eq!(name_or_default(&None, "z".to_string()), "z");
}

pub fn additive_offset(op: Operation) -> f64 {
    if let Operation::Add(offset) = op {
        return offset;
    }
    0.0
}

struct Counter {
    total: usize,
}

impl Counter {
    fn add(&mut self, n: usize) {
        self.total = self.total + n;
    }

    fn sum(&mut self, inputs: &[usize]) {
        for &x in inputs {
            self.add(x);
        }
    }
}

#[test]
fn receiver_accumulates_across_iterations() {
    let mut counter = Counter { total: 4 };
    counter.sum(&[1, 2, 3]);
    assert_eq!(counter.total, 10);
    counter.sum(&[]);
    assert_eq!(counter.total, 10);
}

impl Readings {
    pub fn first(&mut self, key: &str, value: f64) {
        self.samples.entry(key.to_string()).or_insert_with(|| value);
    }
}

#[test]
fn existing_samples_survive_repeated_writes() {
    let mut readings = Readings { samples: Default::default() };
    readings.first("x", 1.0);
    readings.first("x", 2.0);
    assert_eq!(readings.samples["x"], 1.0);
}

pub fn advance(start: usize, bound: usize) -> Option<usize> {
    let mut i = start;
    while i < bound {
        i += 1;
    }
    Some(i)
}

pub struct Slots {
    available: usize,
}

impl Slots {
    pub fn take(&mut self, n: usize) -> Result<(), ()> {
        if self.available < n {
            return Err(());
        }
        self.available -= n;
        Ok(())
    }
}

pub fn reserve(start: usize, first: usize, next: usize) -> Result<usize, ()> {
    let mut slots = Slots { available: start };
    let _ = slots.take(first);
    slots.take(next)?;
    Ok(slots.available)
}

pub fn separators(c: char) -> Vec<char> {
    if matches!(c, ',' | ';') {
        return vec![c, c];
    }
    vec![]
}

pub fn checked_advance(start: usize, bound: usize, allowed: Result<(), ()>) -> Result<usize, ()> {
    let mut i = start;
    while i < bound {
        allowed?;
        i += 1;
    }
    Ok(i)
}

struct Batch {
    values: std::collections::HashMap<String, Slots>,
}
impl Batch {
    fn reduce(&mut self, step: usize) {
        if step == 0 {
            return;
        }
        for item in self.values.values_mut() {
            item.take(step);
        }
    }
}

impl Slots {
    fn consume(&mut self, step: usize) -> bool {
        let result = self.take(step);
        result.is_ok()
    }
}

fn within(value: f64) -> bool {
    (1.0..1000.0).contains(&value)
}

fn included() -> &'static str {
    include_str!("fixture.rs")
}

#[pymodule]
fn module(m: &Bound<'_, PyModule>) -> PyResult<()> {
    m.add_class::<api::Counter>()?;
    Ok(())
}
